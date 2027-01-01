import Networks.DoveVector
import Networks.PackingPrice

/-! Compile a finite matrix presentation directly into a fixed graph for
the rank criterion. -/

namespace Networks.MatrixBody.System

variable {d : ℕ} [NeZero d] {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]

/-- The cliques, readouts, graph and price coefficient are common to every
point of the body and every positive supporting direction. -/
theorem packedBody (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}
    (hs : S.Realizes K) (hK : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    Price.PackedBody K := by
  obtain ⟨hu,hl⟩ := S.compile hs hK
  exact Packing.price_supported S.compiled S.answer K hu hl

/-- For nonnegative prices it suffices to control the nonnegative
supporting directions of the matrix system. -/
theorem packedBody_positive (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}
    (hs : S.PositiveStable K) (ha : ∀ x ∈ K, S.Approaches x) :
    Price.PackedBody K := by
  obtain ⟨hu,hl⟩ := S.compile_positive hs ha
  exact Packing.price_supported S.compiled S.answer K hu hl

/-- Approaching witnesses imply coordinate bounds, so no separate proof
that the body lies in the cube is needed. -/
theorem packedBody_of_realizes (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}
    (hs : S.Realizes K) : Price.PackedBody K :=
  S.packedBody_positive (S.positiveStable_of_stable hs.1) hs.2

/-- The full rank inequality, including supporting directions on the
boundary of the nonnegative orthant. -/
theorem rankCriterion (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}
    (hs : S.PositiveStable K) (ha : ∀ x ∈ K, S.Approaches x) :
    Packing.RankCriterion K := by
  obtain ⟨C,hC,h⟩ := S.compiled_price hs
  refine Packing.rank_criterion S.compiled S.answer K (S.compiled_approaches ha) hC ?_
  intro x hx s hpos hmax n hn F
  have hx' := S.approaches_in_cube (ha x hx)
  have h0 := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (hpos j) (hx' j).1)
  have hsum : ∑ j, s j * x j ≤ ∑ j, s j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hpos j) (hx' j).2
  have bound := h s _ hpos h0 hsum hmax n hn F
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  linarith only [bound]

end Networks.MatrixBody.System
