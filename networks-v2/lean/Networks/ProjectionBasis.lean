import Networks.CoreLower
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Trace

/-! Orthonormal coordinates on the range of a repeated projection. -/
noncomputable section
namespace Networks.CoreScore

open MeasureTheory ProbabilityTheory Letters.Channel Expansion.Projection
open scoped Matrix RealInnerProductSpace

variable {d B : ℕ}

private def tiled (P : Matrix (Fin d) (Fin d) ℝ) (B : ℕ) :
    Matrix (Fin (d * B)) (Fin (d * B)) ℝ :=
  Matrix.of fun i j =>
    let e : Fin (d * B) ≃ Fin d × Fin B := finProdFinEquiv.symm
    if (e i).2 = (e j).2 then P (e i).1 (e j).1 else 0

private theorem tiled_apply (P : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (u v : Fin B) :
    tiled P B (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
      if u = v then P i j else 0 := by
  simp only [tiled, Matrix.of_apply, Equiv.symm_apply_apply]

private theorem tiled_slice (P : Assignment (Fin d)) (x : Space (d * B)) (t : Fin B) :
    slice t ((tiled P.val B).toEuclideanLin x) = project P t x := by
  ext i
  change ((tiled P.val B) *ᵥ x) (finProdFinEquiv (i,t)) = (P.val *ᵥ slice t x) i
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [tiled_apply, Matrix.mulVec, dotProduct]
  rfl

private theorem slice_ext {x y : Space (d * B)} (h : ∀ t : Fin B, slice t x = slice t y) :
    x = y := by
  ext i
  obtain ⟨⟨j,t⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := B)).surjective i
  exact congrFun (h t) j

private theorem tiled_idempotent (P : Assignment (Fin d)) (B : ℕ) :
    IsIdempotentElem (tiled P.val B).toEuclideanLin := by
  unfold IsIdempotentElem
  apply LinearMap.ext
  intro x
  apply slice_ext
  intro t
  rw [mul_apply_eq_comp, tiled_slice]
  change P.val *ᵥ slice t ((tiled P.val B).toEuclideanLin x) = _
  rw [tiled_slice]
  change P.val *ᵥ (P.val *ᵥ slice t x) = P.val *ᵥ slice t x
  rw [Matrix.mulVec_mulVec, P.property.2]

private theorem tiled_symmetric (P : Assignment (Fin d)) (B : ℕ) :
    (tiled P.val B).toEuclideanLin.IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  obtain ⟨⟨a,u⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := B)).surjective i
  obtain ⟨⟨b,v⟩,rfl⟩ := (finProdFinEquiv (m := d) (n := B)).surjective j
  simp only [Matrix.transpose_apply, tiled_apply, eq_comm (a := v),
    show P.val b a = P.val a b from congrArg (fun M => M a b) P.property.1]

private theorem trace_euclidean (P : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.trace ℝ _ P.toEuclideanLin = P.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private theorem tiled_trace (P : Assignment (Fin d)) (B : ℕ) :
    (tiled P.val B).trace = B * P.val.trace := by
  rw [Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Matrix.trace, tiled_apply, Finset.mul_sum]

private theorem trace_rank (P : Assignment (Fin d)) (B : ℕ) :
    (Module.finrank ℝ (LinearMap.range (tiled P.val B).toEuclideanLin) : ℝ) =
      B * P.val.trace := by
  have he := (LinearMap.IsIdempotentElem.isProj_range _ (tiled_idempotent P B)).trace
  rw [trace_euclidean, tiled_trace] at he
  exact he.symm

private theorem base_rank (P : Assignment (Fin d)) :
    ∃ r : ℕ, rank P = (r : ℝ)/d ∧ ∀ B : ℕ,
    Module.finrank ℝ (LinearMap.range (tiled P.val B).toEuclideanLin) = r * B := by
  let r := Module.finrank ℝ (LinearMap.range (tiled P.val 1).toEuclideanLin)
  have he : (r : ℝ) = P.val.trace := by simpa using trace_rank P 1
  refine ⟨r,?_,?_⟩
  · rw [rank,Capacity.Edge.tau,Fintype.card_fin,he]
  · intro B
    have h : (Module.finrank ℝ (LinearMap.range (tiled P.val B).toEuclideanLin) : ℝ) =
        ((r * B : ℕ) : ℝ) := by
      rw [trace_rank, Nat.cast_mul, he, mul_comm]
    exact_mod_cast h

private theorem std_preserving {r n : ℕ} (E : Space r →ₗᵢ[ℝ] Space n)
    (D : Space n →ₗ[ℝ] Space r) (ha : ∀ y x, ⟪D y,x⟫ = ⟪y,E x⟫) :
    MeasurePreserving D (stdGaussian (Space n)) (stdGaussian (Space r)) := by
  have hm := D.continuous_of_finiteDimensional.measurable
  refine ⟨hm, Measure.ext_of_charFun ?_⟩
  funext x
  have he : charFun ((stdGaussian (Space n)).map D) x =
      charFun (stdGaussian (Space n)) (E x) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [ha]
  rw [he, charFun_stdGaussian, charFun_stdGaussian, E.norm_map]

/-- The basis of the range need not be computable. It is local to the
code and does not enter the rational description of any channel. -/
theorem projectionCoordinates : ProjectionCoordinates := by
  intro d _ P
  obtain ⟨r, hr, hdim⟩ := base_rank P
  refine ⟨r, hr, ?_⟩
  intro B
  let A := (tiled P.val B).toEuclideanLin
  have ha : LinearMap.IsProj (LinearMap.range A) A :=
    LinearMap.IsIdempotentElem.isProj_range _ (tiled_idempotent P B)
  have hs : A.IsSymmetric := tiled_symmetric P B
  have hk : Module.finrank ℝ (LinearMap.range A) = r * B := hdim B
  let e : Space (r * B) ≃ₗᵢ[ℝ] LinearMap.range A := by
    rw [← hk]
    exact (stdOrthonormalBasis ℝ (LinearMap.range A)).repr.symm
  let E := (LinearMap.range A).subtypeₗᵢ.comp e.toLinearIsometry
  let D := e.symm.toLinearEquiv.toLinearMap.comp A.rangeRestrict
  have hfix (x : Space (r * B)) : A (E x) = E x := ha.map_id _ (e x).property
  have he (y : Space (d * B)) : e (D y) = A.rangeRestrict y := e.apply_symm_apply _
  refine ⟨E, D, ?_, std_preserving E D ?_, ?_, ?_⟩
  · intro x
    apply e.injective
    rw [he]
    exact Subtype.ext (hfix x)
  · intro y x
    rw [← e.inner_map_map, he]
    change ⟪A y, E x⟫ = ⟪y, E x⟫
    rw [hs y (E x), hfix]
  · intro x t
    rw [← tiled_slice]
    exact congrArg (slice t) (hfix x)
  · intro y z h
    apply e.injective
    rw [he, he]
    apply Subtype.ext
    change A y = A z
    apply slice_ext
    intro t
    change slice t ((tiled P.val B).toEuclideanLin y) = slice t ((tiled P.val B).toEuclideanLin z)
    rw [tiled_slice, tiled_slice, h t]

#print axioms projectionCoordinates

end Networks.CoreScore
