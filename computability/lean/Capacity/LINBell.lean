import LinearTest.Operator
import Mathlib.Analysis.Matrix.Order

/-!
# Real POVMs in the Xu game semantics

Entrywise complexification preserves positivity and completeness. With the Bell
state, the Born probability of real effects is their normalized product trace.
-/

noncomputable section

namespace Capacity.LIN

open Matrix LinearTest.Game
open scoped Matrix Kronecker ComplexOrder BigOperators MatrixOrder

private theorem complexify_positive {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : (Complex.ofRealHom.mapMatrix M).PosSemidef := by
  obtain ⟨U, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [map_mul]
  have h : Complex.ofRealHom.mapMatrix (star U) = (Complex.ofRealHom.mapMatrix U)ᴴ := by
    ext i j
    change Complex.ofReal (star (U j i)) = star (Complex.ofReal (U j i))
    simp
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- View real effects as complex effects on the same finite-dimensional space. -/
def liftPOVM {k : ℕ} {X : Type} [Fintype X] (A : X → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ a, (A a).PosSemidef) (ht : ∑ a, A a = 1) : POVM (Fin k) X where
  effect a := Complex.ofRealHom.mapMatrix (A a)
  positive a := complexify_positive (ha a)
  complete := by rw [← map_sum, ht, map_one]

private theorem trace_flatten_one {k : ℕ} (U : Matrix (Fin k) (Fin k) ℂ) :
    ((flatten (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ * flatten U).trace = U.trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, flatten, Matrix.one_apply]

private theorem trace_real_lift {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) :
    (Complex.ofRealHom.mapMatrix U).trace.re = U.trace := by
  change (∑ i, Complex.ofReal (U i i)).re = ∑ i, U i i
  simp [Complex.re_sum]

/-- The normalized real trace agrees with the probability of the lifted effects. -/
theorem bell_lift {k : ℕ} [NeZero k] {X Y : Type} [Fintype X] [Fintype Y]
    (A : X → Matrix (Fin k) (Fin k) ℝ) (B : Y → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ a, (A a).PosSemidef) (hb : ∀ b, (B b).PosSemidef)
    (ht : ∑ a, A a = 1) (hu : ∑ b, B b = 1) (a : X) (b : Y) :
    born (bell (Fin k)) (liftPOVM A ha ht) (liftPOVM B hb hu) a b =
      (A a * B b).trace / (k : ℝ) := by
  let c : ℝ := (Real.sqrt (k : ℝ))⁻¹
  let V := flatten (1 : Matrix (Fin k) (Fin k) ℂ)
  let A' := Complex.ofRealHom.mapMatrix (A a)
  let B' := Complex.ofRealHom.mapMatrix (B b)
  have hstate : flatten (LinearTest.Measurement.state (Fin k)) = c • V := by
    ext i j
    simp [flatten, LinearTest.Measurement.state, c, V]
  have htranspose : (B')ᵀ = B' := by
    ext i j
    have hij := congr_fun (congr_fun (hb b).isHermitian.eq i) j
    change Complex.ofReal (B b j i) = Complex.ofReal (B b i j)
    exact congrArg Complex.ofReal (by simpa [Matrix.conjTranspose_apply] using hij)
  change ((flatten (LinearTest.Measurement.state (Fin k)) *
    (flatten (LinearTest.Measurement.state (Fin k)))ᴴ * (A' ⊗ₖ B')).trace).re = _
  rw [hstate, Matrix.mul_assoc, Matrix.trace_mul_comm (c • V), Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  dsimp only [V]
  rw [flatten_action, Matrix.mul_one, htranspose, trace_flatten_one]
  change (c • c • (Complex.ofRealHom.mapMatrix (A a) *
    Complex.ofRealHom.mapMatrix (B b)).trace).re = _
  rw [← map_mul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, trace_real_lift]
  rw [← mul_assoc, ← sq, show c ^ 2 = (k : ℝ)⁻¹ by
    rw [show c = (Real.sqrt (k : ℝ))⁻¹ by rfl, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)],
    div_eq_mul_inv, mul_comm]

end Capacity.LIN
