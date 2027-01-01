import Networks.PackingBase
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The forbidden edges retain the whole loss of the test after the lift.
Each ordered forbidden pair gives one distinct edge in each copy. -/

noncomputable section
namespace Networks.Packing.Test

open Expansion.Projection
open scoped Classical

variable {Q R : Type} {A : Q → Type} {k n : ℕ} {d : Type} [Fintype d]
variable (S : Test Q A k)

private abbrev Index (A : Q → Type) (k : ℕ) :=
  Σ e : Q × Q, (A e.1 × A e.2) × Slot k

private def badEdge (R : Type) (i : Index A k) : Vertex Q R k × Vertex Q R k :=
  (.inl (S.answer i.1.1 i.2.2 i.2.1.1), .inl (S.answer i.1.2 i.2.2 i.2.1.2))

private theorem badEdge_injective : Function.Injective (S.badEdge R) := by
  rintro ⟨⟨x,y⟩,⟨a,c⟩,t⟩ ⟨⟨x',y'⟩,⟨a',c'⟩,t'⟩ he
  have h₁ := Sum.inl.inj (congrArg Prod.fst he)
  have h₂ := Sum.inl.inj (congrArg Prod.snd he)
  have hx : x = x' := congrArg (fun p : Old Q k => p.1.1) h₁
  have hy : y = y' := congrArg (fun p : Old Q k => p.1.1) h₂
  subst x' y'
  have ht : t = t' := Option.some.inj (congrArg (fun p : Old Q k => p.1.2) h₁)
  have ha : a = a' := S.injective x (Fin.castSucc_injective _ (congrArg Prod.snd h₁))
  have hc : c = c' := S.injective y (Fin.castSucc_injective _ (congrArg Prod.snd h₂))
  subst t' a' c'
  rfl

/-- Only the same-copy forbidden edges can contribute to the lift's loss.
Their `k+1` copies exactly cancel the trace normalization factor. -/
theorem loss_lift [Fintype Q] [Fintype R]
    (b : R → (x : Q) × A x) (F : ∀ x, A x → Assignment (Fin n))
    (Y : Vertex Q R k → Assignment d)
    (hc : ∀ (j : Clique Q k) (s r : Slot k), s < r →
      overlap (Y (.inl (j,s))) (Y (.inl (j,r))) = 0)
    (hf : ∀ x t s, S.Filler x s →
      overlap (Y (.inl (copy x t s))) (Y (.inl (anchor x t))) = 0)
    (ho : ∀ x t a u, u ≠ t → u ≠ t.succAbove (S.color x a) →
      overlap (Y (.inl (S.answer x t a))) (Y (.inl (anchor x u))) = 0)
    (ha : ∀ x y t u, (x,y) ∈ S.H → t ≠ u →
      overlap (Y (.inl (anchor x t))) (Y (.inl (anchor y u))) = 0)
    (hfor : ∀ x y t a c, (x,y) ∈ S.H → (a,c) ∈ S.forbidden x y →
      overlap (Y (.inl (S.answer x t a))) (Y (.inl (S.answer y t c))) =
        overlap (F x a) (F y c) / ((k+1 : ℕ) : ℝ))
    (hwa : ∀ t j u, u ≠ t →
      overlap (Y (.inl (anchor (b j).1 u))) (Y (.inr (t,j))) = 0)
    (hwp : ∀ t j s, s ≠ (S.color (b j).1 (b j).2).castSucc →
      overlap (Y (.inl (copy (b j).1 t s))) (Y (.inr (t,j))) = 0) :
    Expansion.loss (S.edges b) overlap Y = S.loss F := by
  let I : Finset (Index A k) :=
    S.H.sigma (fun e => S.forbidden e.1 e.2 ×ˢ (Finset.univ : Finset (Slot k)))
  let w (e : Vertex Q R k × Vertex Q R k) := overlap (Y e.1) (Y e.2)
  have hsub : I.image (S.badEdge R) ⊆ S.edges b := by
    intro e he
    obtain ⟨⟨⟨x,y⟩,⟨a,c⟩,t⟩, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hxy, hp⟩ := Finset.mem_sigma.mp hi
    have hac := (Finset.mem_product.mp hp).1
    exact S.old_mem_edges b (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨x,y,t,a,c,hxy,hac,rfl,rfl⟩))))
  have hz : ∀ e ∈ S.edges b, e ∉ I.image (S.badEdge R) → w e = 0 := by
    rintro ⟨v,z⟩ he hn
    rcases (S.mem_edges b v z).mp he with
      ⟨i,j,hij,rfl,rfl⟩ | ⟨t,j,u,h,rfl,rfl⟩ | ⟨t,j,s,h,rfl,rfl⟩
    · rcases hij with ⟨j,s,r,h,rfl,rfl⟩ | ⟨x,t,s,h,rfl,rfl⟩ |
        ⟨x,t,a,u,h,h',rfl,rfl⟩ | ⟨x,y,t,u,h,h',rfl,rfl⟩ |
        ⟨x,y,t,a,c,h,h',rfl,rfl⟩
      · exact hc j s r h
      · exact hf x t s h
      · exact ho x t a u h h'
      · exact ha x y t u h h'
      · exact (hn (Finset.mem_image.mpr ⟨⟨(x,y),(a,c),t⟩, Finset.mem_sigma.mpr
          ⟨h,Finset.mem_product.mpr ⟨h',Finset.mem_univ _⟩⟩,rfl⟩)).elim
    · exact hwa t j u h
    · exact hwp t j s h
  change (∑ e ∈ S.edges b, w e) = _
  rw [← Finset.sum_subset hsub hz, Finset.sum_image S.badEdge_injective.injOn]
  unfold I loss
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ hxy
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  rintro ⟨a,c⟩ hac
  calc
    _ = ∑ _t : Slot k, overlap (F x a) (F y c) / ((k+1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun t _ => hfor x y t a c hxy hac
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)]
end Networks.Packing.Test
