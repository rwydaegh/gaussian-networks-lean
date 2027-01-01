import Networks.GapAugEncodeCodec
import Networks.GapCoreYes
import Networks.GapCopies
import Capacity.ChannelCode

/-! Effective access to the replicated graph and its rational core gains. -/

namespace Networks.GapAugEncode

open Capacity GapCore

/-- Only adjacency of the original graph needs to be supplied by the
reduction. Coordinates outside the graph may return any Boolean. -/
structure GraphAccess {slots : ℕ} (count : ℕ → ℕ)
    (E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)) where
  edge : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  effective : Computable edge
  correct : ∀ e (i j : Vertex (Fin (count e)) (Fin slots)),
    edge (e, i.1.val, i.2.val, j.1.val, j.2.val) = decide ((i,j) ∈ E e)

section Comp

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem comp_nat_add {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a + y a) := Primrec.nat_add.to_comp.comp hx hy

theorem comp_nat_sub {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a - y a) := Primrec.nat_sub.to_comp.comp hx hy

theorem comp_nat_mul {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a * y a) := Primrec.nat_mul.to_comp.comp hx hy

theorem comp_nat_div {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a / y a) := Primrec.nat_div.to_comp.comp hx hy

theorem comp_nat_mod {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a % y a) := Primrec.nat_mod.to_comp.comp hx hy

theorem comp_nat_pow {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a ^ y a) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hx hy

theorem comp_eq [DecidableEq B] {x y : A → B} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => decide (x a = y a)) := Primrec.eq.decide.to_comp.comp hx hy

theorem comp_nat_lt {x y : A → ℕ} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => decide (x a < y a)) := Primrec.nat_lt.decide.to_comp.comp hx hy

theorem comp_and {x y : A → Bool} (hx : Computable x) (hy : Computable y) :
    Computable (fun a => x a && y a) := Primrec.and.to_comp.comp hx hy

theorem comp_ite {P : A → Prop} [DecidablePred P] {x y : A → B}
    (hP : Computable (fun a => decide (P a))) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => if P a then x a else y a) :=
  (Computable.cond hP hx hy).of_eq (fun a => by simp [Bool.cond_eq_ite])

end Comp

private def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The order on vertices is copy, question, then slot. -/
def vertexIndex (r n slots : ℕ) :
    Vertex (Fin r × Fin n) (Fin slots) ≃ Fin (r * n * slots) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

/-- The low bit records which of the two scalar users belongs to a vertex. -/
def userIndex (r n slots : ℕ) :
    Users (Fin r × Fin n) (Fin slots) ≃ Fin (r * n * slots * 2) :=
  (Equiv.prodCongr (vertexIndex r n slots) boolIndex).trans finProdFinEquiv

theorem vertexIndex_val {r n slots : ℕ} (x : Vertex (Fin r × Fin n) (Fin slots)) :
    (vertexIndex r n slots x).val = x.2.val + slots * (x.1.2.val + n * x.1.1.val) := rfl

theorem userIndex_val {r n slots : ℕ} (x : Users (Fin r × Fin n) (Fin slots)) :
    (userIndex r n slots x).val =
      (if x.2 then 1 else 0) + 2 * (vertexIndex r n slots x.1).val := by
  rcases x with ⟨x, b⟩
  cases b <;> rfl

@[simp] theorem userIndex_div {r n slots : ℕ} (x : Users (Fin r × Fin n) (Fin slots)) :
    (userIndex r n slots x).val / 2 = (vertexIndex r n slots x.1).val := by
  rw [userIndex_val]
  rcases x with ⟨x, b⟩
  cases b
  · simp
  · simp; omega

@[simp] theorem userIndex_mod {r n slots : ℕ} (x : Users (Fin r × Fin n) (Fin slots)) :
    (userIndex r n slots x).val % 2 = if x.2 then 1 else 0 := by
  rw [userIndex_val]
  rcases x with ⟨x, b⟩
  cases b <;> simp <;> omega

private theorem vertexIndex_mod {r n slots : ℕ}
    (x : Vertex (Fin r × Fin n) (Fin slots)) :
    (vertexIndex r n slots x).val % slots = x.2.val := by
  rw [vertexIndex_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.2.isLt]

private theorem vertexIndex_div {r n slots : ℕ}
    (x : Vertex (Fin r × Fin n) (Fin slots)) :
    (vertexIndex r n slots x).val / slots = x.1.2.val + n * x.1.1.val := by
  have hp : 0 < slots := Nat.zero_lt_of_lt x.2.isLt
  rw [vertexIndex_val, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt x.2.isLt, zero_add]

section Adj

variable {slots : ℕ} {count : ℕ → ℕ} {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)}
  (A : GraphAccess count E)

/-- On flattened vertex labels, read the original graph only within a copy. -/
def adjacent (e i j : ℕ) : Bool :=
  let n := count e
  decide (i / slots / n = j / slots / n) &&
    A.edge (e, i / slots % n, i % slots, j / slots % n, j % slots)

theorem adjacent_computable (hc : Computable count) :
    Computable (fun t : ℕ × ℕ × ℕ => adjacent A t.1 t.2.1 t.2.2) := by
  have he : Computable (Prod.fst : ℕ × ℕ × ℕ → ℕ) := Computable.fst
  have hi : Computable (fun t : ℕ × ℕ × ℕ => t.2.1) :=
    Computable.fst.comp Computable.snd
  have hj : Computable (fun t : ℕ × ℕ × ℕ => t.2.2) :=
    Computable.snd.comp Computable.snd
  have hn := hc.comp he
  have hia := comp_nat_div hi (Computable.const slots)
  have hja := comp_nat_div hj (Computable.const slots)
  exact comp_and (comp_eq (comp_nat_div hia hn) (comp_nat_div hja hn))
    (A.effective.comp (he.pair ((comp_nat_mod hia hn).pair
      ((comp_nat_mod hi (Computable.const slots)).pair ((comp_nat_mod hja hn).pair
        (comp_nat_mod hj (Computable.const slots)))))))

private theorem mem_copyEdges {r : ℕ} (e : ℕ)
    (i j : Vertex (Fin r × Fin (count e)) (Fin slots)) :
    (i,j) ∈ copyEdges (B := Fin r) (E e) ↔
      i.1.1 = j.1.1 ∧ ((i.1.2,i.2),(j.1.2,j.2)) ∈ E e := by
  simp only [copyEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨b, f, hf, he⟩
    change (((b,f.1.1),f.1.2),((b,f.2.1),f.2.2)) = (i,j) at he
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    dsimp only at hi hj
    rw [← hi, ← hj]
    exact ⟨rfl,hf⟩
  · rintro ⟨hb,hE⟩
    refine ⟨i.1.1, _, hE, ?_⟩
    change (((i.1.1,i.1.2),i.2),((i.1.1,j.1.2),j.2)) = (i,j)
    rcases i with ⟨⟨bi,qi⟩,si⟩
    rcases j with ⟨⟨bj,qj⟩,sj⟩
    change bi = bj at hb
    subst bj
    rfl

theorem adjacent_correct {r : ℕ} (e : ℕ)
    (i j : Vertex (Fin r × Fin (count e)) (Fin slots)) :
    adjacent A e (vertexIndex r (count e) slots i) (vertexIndex r (count e) slots j) =
      decide ((i,j) ∈ copyEdges (B := Fin r) (E e)) := by
  have hp : 0 < count e := Nat.zero_lt_of_lt i.1.2.isLt
  dsimp only [adjacent]
  rw [vertexIndex_mod, vertexIndex_mod, vertexIndex_div, vertexIndex_div]
  rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt i.1.2.isLt, Nat.div_eq_of_lt j.1.2.isLt]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.1.2.isLt, Nat.mod_eq_of_lt j.1.2.isLt]
  rw [A.correct e (i.1.2,i.2) (j.1.2,j.2)]
  simp [mem_copyEdges, Fin.ext_iff]

end Adj

/-- Coded core gains use five fixed rational values and zero. -/
def coreCode (adj : ℕ → ℕ → Bool) (l : Links) (v u : ℕ) : QCode :=
  let vb := v % 2 = 0
  let ub := u % 2 = 0
  if v / 2 = u / 2 then
    if vb then
      if ub then QCode.ofRat l.a else QCode.ofRat (l.weak * l.b)
    else
      if ub then QCode.ofRat (l.noise * l.a) else QCode.ofRat (l.noise * l.b)
  else if (decide vb && decide ub && adj (u / 2) (v / 2)) then
    QCode.ofRat (l.weak * l.edge * l.a)
  else natCode 0

theorem coreCode_computable {A : Type} [Primcodable A] {adj : A → ℕ → ℕ → Bool}
    (ha : Computable (fun t : A × ℕ × ℕ => adj t.1 t.2.1 t.2.2)) (l : Links) :
    Computable (fun t : A × ℕ × ℕ => coreCode (adj t.1) l t.2.1 t.2.2) := by
  have he : Computable (Prod.fst : A × ℕ × ℕ → A) := Computable.fst
  have hv : Computable (fun t : A × ℕ × ℕ => t.2.1) :=
    Computable.fst.comp Computable.snd
  have hu : Computable (fun t : A × ℕ × ℕ => t.2.2) :=
    Computable.snd.comp Computable.snd
  have hv' := comp_nat_div hv (Computable.const 2)
  have hu' := comp_nat_div hu (Computable.const 2)
  have hvb := comp_eq (comp_nat_mod hv (Computable.const 2)) (Computable.const 0)
  have hub := comp_eq (comp_nat_mod hu (Computable.const 2)) (Computable.const 0)
  unfold coreCode
  exact comp_ite (comp_eq hv' hu')
    (comp_ite hvb (comp_ite hub (Computable.const _) (Computable.const _))
      (comp_ite hub (Computable.const _) (Computable.const _)))
    (comp_ite ((comp_and (comp_and hvb hub) (ha.comp (he.pair (hu'.pair hv')))).of_eq
      fun t => by simp) (Computable.const _) (Computable.const _))

theorem coreCode_correct {slots r : ℕ} {count : ℕ → ℕ}
    {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)}
    (A : GraphAccess count E) (l : Links) (e : ℕ)
    (v u : Users (Fin r × Fin (count e)) (Fin slots)) :
    (coreCode (adjacent A e) l (userIndex r (count e) slots v)
      (userIndex r (count e) slots u)).val =
        (channel (copyEdges (B := Fin r) (E e)) l).gain v u := by
  rcases v with ⟨v, _ | _⟩ <;> rcases u with ⟨u, _ | _⟩ <;>
    by_cases h : v = u <;>
      simp [coreCode, channel, ScalarIC.unit, GapCore.gain, h, ← Fin.ext_iff, adjacent_correct]
  split <;> simp

end Networks.GapAugEncode
