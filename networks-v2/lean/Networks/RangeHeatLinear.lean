import Networks.RangeHeatScoreStein
import Networks.HeatTransportKnothe

/-! Standardize the linear coefficient of the component score. -/
noncomputable section
namespace Networks.HeatFlow
open MeasureTheory Letters.Channel Matrix Heat
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {H : CovMatrix n}

private theorem sqrt_cancel (hH : H.PosDef) (x : Fin n → ℝ) :
    CFC.sqrt H *ᵥ (H⁻¹ *ᵥ (CFC.sqrt H *ᵥ x)) = x := by
  let L := CFC.sqrt H
  have hh : L * L = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have he : Function.Injective (fun y : Fin n → ℝ => L *ᵥ y) := by
    intro a b hab
    have hu : covarianceSqrtEquiv hH (WithLp.toLp 2 a) =
        covarianceSqrtEquiv hH (WithLp.toLp 2 b) := congrArg (WithLp.toLp 2) hab
    exact congrArg WithLp.ofLp ((covarianceSqrtEquiv hH).injective hu)
  apply he
  change L *ᵥ (L *ᵥ (H⁻¹ *ᵥ (L *ᵥ x))) = L *ᵥ x
  rw [mulVec_mulVec,hh,mulVec_mulVec,Matrix.mul_nonsing_inv _ hH.det_pos.ne'.isUnit,
    one_mulVec]

theorem standardized_component (hH : H.PosDef) (x v : Space n) :
    (∑ i, componentScore H (covarianceSqrtEquiv hH x) i * covarianceSqrtEquiv hH v i) =
      ⟪x,v⟫ := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change (H⁻¹ *ᵥ (CFC.sqrt H *ᵥ x.ofLp)) ⬝ᵥ (CFC.sqrt H *ᵥ v.ofLp) = _
  have hs : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg H).isSelfAdjoint.star_eq
  rw [dotProduct_mulVec, ← mulVec_transpose,hs,sqrt_cancel hH]

variable (X : Ω → Space n) (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1)
include hH hp hp1

/-- Component-wise integration with a pair of arbitrary test vectors. -/
theorem score_integral_inner (a u v : Space n) :
    (∫ y, gaussianDensity H (y - a) * (⟪u, WithLp.toLp 2 (score p X H y)⟫ *
      ∑ i, componentScore H (y - a) i * v i)) =
        ⟪u,toEuclideanCLM (𝕜 := ℝ) (meanScoreDerivative p X H a) v⟫ := by
  let F (j i : Fin n) (y : Space n) := (u j * v i) *
    (gaussianDensity H (y-a) * score p X H y j * componentScore H (y-a) i)
  have hi (j i : Fin n) : Integrable (F j i) :=
    (integrable_component_score_mul X hH hp hp1 a j i).const_mul _
  have he (y : Space n) :
      gaussianDensity H (y - a) * (⟪u, WithLp.toLp 2 (score p X H y)⟫ *
        ∑ i, componentScore H (y - a) i * v i) = ∑ j, ∑ i, F j i y := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hi j i)]
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change _ = (meanScoreDerivative p X H a *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => hi j i)]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [integral_const_mul,component_stein X hH hp hp1]
  ring

end Networks.HeatFlow

