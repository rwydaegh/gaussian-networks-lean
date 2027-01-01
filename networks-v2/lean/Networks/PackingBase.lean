import Networks.Expansion
import Mathlib.Data.Fin.Tuple.Basic

/-! A question test with a palette of k colours and k+1 slots per clique.
For each copy t, the private anchor for colour h is t.succAbove h.
Thus distinct colours give distinct private anchors, all different from t. -/

noncomputable section
namespace Networks.Packing

open Expansion.Projection
open scoped Classical

structure Test (Q : Type) (A : Q → Type) (k : ℕ) where
  H : Finset (Q × Q)
  loopless : ∀ x, (x,x) ∉ H
  forbidden : ∀ x y, Finset (A x × A y)
  color : ∀ x, A x → Fin k
  injective : ∀ x, Function.Injective (color x)
  distinct : ∀ x y, (x,y) ∈ H → ∀ a b, (a,b) ∈ forbidden x y → color x a ≠ color y b

abbrev Slot (k : ℕ) := Fin (k+1)
abbrev Clique (Q : Type) (k : ℕ) := Q × Option (Slot k)
abbrev Old (Q : Type) (k : ℕ) := Clique Q k × Slot k
abbrev Vertex (Q R : Type) (k : ℕ) := Old Q k ⊕ (Slot k × R)

variable {Q R : Type} {A : Q → Type} {k n : ℕ}

def PVM [∀ x, Fintype (A x)] (F : ∀ x, A x → Assignment (Fin n)) : Prop :=
  (∀ x, (∑ a, (F x a).val) = 1) ∧ (∀ x a b, a ≠ b → (F x a).val * (F x b).val = 0)

def anchor (x : Q) (t : Slot k) : Old Q k := ((x,none), t)
def copy (x : Q) (t s : Slot k) : Old Q k := ((x,some t), s)

namespace Test
variable (S : Test Q A k)

def loss (F : ∀ x, A x → Assignment (Fin n)) : ℝ :=
  ∑ e ∈ S.H, ∑ a ∈ S.forbidden e.1 e.2, overlap (F e.1 a.1) (F e.2 a.2)

def Degree (d : ℕ) : Prop :=
  (∀ x, (S.H.filter fun e => e.1 = x).card ≤ d) ∧
  (∀ x, (S.H.filter fun e => e.2 = x).card ≤ d)

def answer (x : Q) (t : Slot k) (a : A x) : Old Q k := copy x t (S.color x a).castSucc
def Filler (x : Q) (s : Slot k) : Prop := ¬ ∃ a, (S.color x a).castSucc = s

def OldRel (v w : Old Q k) : Prop :=
  (∃ j s r, s < r ∧ v = (j,s) ∧ w = (j,r)) ∨
  (∃ x t s, S.Filler x s ∧ v = copy x t s ∧ w = anchor x t) ∨
  (∃ x t a u, u ≠ t ∧ u ≠ t.succAbove (S.color x a) ∧
    v = S.answer x t a ∧ w = anchor x u) ∨
  (∃ x y t u, (x,y) ∈ S.H ∧ t ≠ u ∧ v = anchor x t ∧ w = anchor y u) ∨
  (∃ x y t a b, (x,y) ∈ S.H ∧ (a,b) ∈ S.forbidden x y ∧
    v = S.answer x t a ∧ w = S.answer y t b)

def oldEdges [Fintype Q] : Finset (Old Q k × Old Q k) :=
  Finset.univ.filter fun e => S.OldRel e.1 e.2

@[simp] theorem mem_oldEdges [Fintype Q] (v w : Old Q k) :
    (v,w) ∈ S.oldEdges ↔ S.OldRel v w := by simp [oldEdges]

variable (b : R → (x : Q) × A x)

def EdgeRel (v w : Vertex Q R k) : Prop :=
  (∃ i j, S.OldRel i j ∧ v = .inl i ∧ w = .inl j) ∨
  (∃ t j u, u ≠ t ∧ v = .inl (anchor (b j).1 u) ∧ w = .inr (t,j)) ∨
  (∃ t j s, s ≠ (S.color (b j).1 (b j).2).castSucc ∧
    v = .inl (copy (b j).1 t s) ∧ w = .inr (t,j))

def edges [Fintype Q] [Fintype R] : Finset (Vertex Q R k × Vertex Q R k) :=
  Finset.univ.filter fun e => S.EdgeRel b e.1 e.2

@[simp] theorem mem_edges [Fintype Q] [Fintype R] (v w : Vertex Q R k) :
    (v,w) ∈ S.edges b ↔ S.EdgeRel b v w := by simp [edges]

theorem oldRel_ne {v w : Old Q k} (h : S.OldRel v w) : v ≠ w := by
  rcases h with ⟨j,s,r,hlt,rfl,rfl⟩ | ⟨x,t,s,_,rfl,rfl⟩ |
    ⟨x,t,a,u,_,_,rfl,rfl⟩ | ⟨x,y,t,u,_,hne,rfl,rfl⟩ | ⟨x,y,t,a,c,hH,_,rfl,rfl⟩
  · exact fun he => (ne_of_lt hlt) (congrArg Prod.snd he)
  · simp [copy, anchor]
  · simp [answer, copy, anchor]
  · exact fun he => hne (congrArg Prod.snd he)
  · intro he
    have hxy : x = y := congrArg (fun v : Old Q k => v.1.1) he
    exact S.loopless x (hxy ▸ hH)

theorem oldEdges_loopless [Fintype Q] (v : Old Q k) : (v,v) ∉ S.oldEdges :=
  fun h => S.oldRel_ne ((S.mem_oldEdges v v).mp h) rfl

theorem edges_loopless [Fintype Q] [Fintype R] (v : Vertex Q R k) : (v,v) ∉ S.edges b := by
  intro h
  rcases (S.mem_edges b v v).mp h with ⟨i,j,hij,rfl,he⟩ | ⟨t,j,u,_,rfl,he⟩ |
    ⟨t,j,s,_,rfl,he⟩
  · exact S.oldRel_ne hij (Sum.inl.inj he)
  · cases he
  · cases he

theorem old_mem_edges [Fintype Q] [Fintype R] {v w : Old Q k} (h : S.OldRel v w) :
    (.inl v, .inl w) ∈ S.edges b :=
  (S.mem_edges b _ _).mpr (Or.inl ⟨v,w,h,rfl,rfl⟩)

theorem clique_subset [Fintype Q] [Fintype R] (j : Clique Q k) :
    cliqueEdges id (Slot k × R) j ⊆ S.edges b := by
  intro e he
  simp only [cliqueEdges, Expansion.clique, Finset.mem_image, Finset.mem_filter] at he
  obtain ⟨⟨s,r⟩,hs,rfl⟩ := he
  exact S.old_mem_edges b (Or.inl ⟨j,s,r,hs.2,rfl,rfl⟩)

end Test
end Networks.Packing
