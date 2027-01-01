import Networks.PriceLowerBase
import Networks.ProjectionBasis
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Repeated projections preserve the operator bound on each physical edge.
The decoder supplied by the existing AWGN coordinates contracts norms
because it preserves standard Gaussian noise.
-/

noncomputable section

namespace Networks.Price

open Expansion.Projection MeasureTheory ProbabilityTheory Letters.Channel
open CoreScore
open scoped Matrix RealInnerProductSpace

variable {d B r s : ℕ}

private theorem norm_adjoint (D : Space d →ₗ[ℝ] Space r)
    (hD : MeasurePreserving D (stdGaussian _) (stdGaussian _)) (t : Space r) :
    ‖D.adjoint t‖ = ‖t‖ := by
  have he : charFun ((stdGaussian (Space d)).map D) t =
      charFun (stdGaussian (Space d)) (D.adjoint t) := by
    rw [charFun_apply, charFun_apply, integral_map hD.measurable.aemeasurable (by fun_prop)]
    simp_rw [LinearMap.adjoint_inner_right]
  rw [hD.map_eq, charFun_stdGaussian, charFun_stdGaussian] at he
  have hr : Real.exp (-‖t‖ ^ 2 / 2) = Real.exp (-‖D.adjoint t‖ ^ 2 / 2) := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  have h := Real.exp_injective hr
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h]

private theorem dec_norm_le (C : Coordinates d B r) (y : Space (d * B)) :
    ‖C.dec y‖ ≤ ‖y‖ := by
  by_cases h : C.dec y = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  have he := real_inner_le_norm y (C.dec.adjoint (C.dec y))
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    norm_adjoint C.dec C.noise, sq] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr h)

private def block (x : Space (d * B)) (t : Fin B) : Space d :=
  WithLp.toLp 2 (slice t x)

private theorem norm_blocks (x : Space (d * B)) :
    ‖x‖ ^ 2 = ∑ t : Fin B, ‖block x t‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private def projected (P : Assignment (Fin d)) (x : Space (d * B)) : Space (d * B) :=
  WithLp.toLp 2 fun i =>
    let j := (finProdFinEquiv (m := d) (n := B)).symm i
    project P j.2 x j.1

private theorem projected_slice (P : Assignment (Fin d)) (x : Space (d * B)) (t : Fin B) :
    slice t (projected P x) = project P t x := by
  ext i
  change project P (finProdFinEquiv.symm (finProdFinEquiv (i,t))).2 x
    (finProdFinEquiv.symm (finProdFinEquiv (i,t))).1 = _
  rw [Equiv.symm_apply_apply]

private theorem projected_fixed (P : Assignment (Fin d)) (x : Space (d * B)) (t : Fin B) :
    project P t (projected P x) = project P t x := by
  change P.val *ᵥ slice t (projected P x) = _
  rw [projected_slice]
  change P.val *ᵥ (P.val *ᵥ slice t x) = P.val *ᵥ slice t x
  rw [Matrix.mulVec_mulVec, P.property.2]

private theorem projected_block (P : Assignment (Fin d)) (x : Space (d * B)) (t : Fin B) :
    block (projected P x) t = P.val.toEuclideanLin (block x t) := by
  unfold block
  rw [projected_slice]
  rfl

private theorem coordinates (P : Assignment (Fin d)) (hd : 0 < d) :
    ∃ r : ℕ, rank P = (r : ℝ) / d ∧ ∀ B : ℕ, ∃ C : Coordinates d B r,
      (∀ u t, project P t (C.enc u) = slice t (C.enc u)) ∧
      (∀ x, C.dec (projected P x) = C.dec x) := by
  obtain ⟨r, hr, hc⟩ := projectionCoordinates d hd P
  refine ⟨r, hr, ?_⟩
  intro B
  obtain ⟨E, D, hl, hn, he, hd'⟩ := hc B
  exact ⟨⟨E, D, hl, hn⟩, he, fun x => hd' _ _ (projected_fixed P x)⟩

private theorem edge_bound (P Q : Assignment (Fin d)) (C : Coordinates d B r)
    (D : Coordinates d B s)
    (hc : ∀ x, C.dec (projected P x) = C.dec x)
    (hd : ∀ u t, project Q t (D.enc u) = slice t (D.enc u))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x, ‖P.val.toEuclideanLin (Q.val.toEuclideanLin x)‖ ≤ δ * ‖x‖)
    (u : Space (s * B)) : ‖C.dec (D.enc u)‖ ≤ δ * ‖u‖ := by
  rw [← hc]
  refine (dec_norm_le _ _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
  rw [mul_pow, ← D.enc.norm_map u, norm_blocks, norm_blocks, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hfix : Q.val.toEuclideanLin (block (D.enc u) t) = block (D.enc u) t :=
    congrArg (WithLp.toLp 2) (hd u t)
  have he := h (block (D.enc u) t)
  rw [hfix] at he
  rw [projected_block, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr he

/-- For any common inner length, one orthonormal basis per sender
implements the trimmed projections without changing the leakage bound. -/
theorem smallDirections_of_trim (ht : Trim) : SmallDirections := by
  intro ι _ A x ha B _ δ hδ
  obtain ⟨d,hd,P,hr,hle⟩ := ht A x ha δ hδ
  choose r he hc using fun i => coordinates (P i) hd
  choose C hf hg using fun i => hc i B
  refine ⟨d,hd,r,C,?_,?_⟩
  · intro i
    rw [← he i]
    exact hr i
  · intro i j hij u
    exact edge_bound (P i) (P j) (C i) (C j) (hg i) (hf j) hδ.le (hle i j hij) u

end Networks.Price
