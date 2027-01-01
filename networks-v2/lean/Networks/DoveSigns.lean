import Networks.DoveCorners
import Mathlib.Tactic.Abel

/-! The two spectral projections associated with a self-adjoint involution. -/

namespace Networks.Dove

variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- The projection corresponding to the positive sign of an involution. -/
def signProjection (x : R) : R := (1 / 2 : ℚ) • (1 + x)

theorem two_mul_signProjection (x : R) : 2 * signProjection x = 1 + x := by
  unfold signProjection
  calc
    2 * ((1 / 2 : ℚ) • (1 + x)) = ((2 : ℚ) * (1 / 2)) • (1 + x) := by
      rw [← smul_smul]
      simp only [Algebra.smul_def, map_ofNat]
    _ = _ := by norm_num

theorem signProjection_sign (x : R) : 2 * signProjection x - 1 = x := by
  rw [two_mul_signProjection]
  abel

theorem signProjection_proj [StarRing R] [StarModule ℚ R] {x : R}
    (hs : star x = x) (hi : x * x = 1) : Projection (signProjection x) := by
  constructor
  · simp only [signProjection, star_smul, star_trivial, star_add, star_one, hs]
  · have hquad : (1 + x) * (1 + x) = (1 + x) + (1 + x) := by
      calc
        _ = 1 + x + x + x * x := by noncomm_ring
        _ = _ := by rw [hi]; abel
    calc
      signProjection x * signProjection x =
          ((1 / 2 : ℚ) * (1 / 2)) • ((1 + x) * (1 + x)) := by
        simp only [signProjection, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = (1 / 2 : ℚ) • (1 + x) := by
        rw [hquad, ← two_smul ℚ (1 + x), smul_smul]
        norm_num

end Networks.Dove
