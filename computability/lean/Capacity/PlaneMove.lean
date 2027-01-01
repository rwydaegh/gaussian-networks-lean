import Capacity.PlaneCoord

/-! The integer transvection formulas agree with the projective action modulo a prime. -/

namespace Capacity.EffectivePlanes

open Capacity.Projective Capacity.SLGenerators
open scoped Matrix

private theorem smul_vec_eq_movedVec (p : ℕ) [Fact p.Prime] (g : Fin 12) (u : ℕ) :
    reduce p (enum g).val • vec p u = movedVec p g.val u := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← label_eq g, reduce_generator]
  change (generator (ZMod p) (label g.val)).val *ᵥ vec p u = movedVec p g.val u
  rw [generator, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.single_mulVec]
  funext k
  by_cases hk : k = (label g.val).1.val.1
  · simp [movedVec, move, vec, Pi.add_apply, hk, hneg]
  · have hv : k.val ≠ (label g.val).1.val.1.val := fun h => hk (Fin.ext h)
    simp [movedVec, move, vec, Pi.add_apply, hk, hv]

theorem moved_ne (p : ℕ) [Fact p.Prime] (g : Fin 12) (u : ℕ) :
    movedVec p g.val u ≠ 0 := by
  rw [← smul_vec_eq_movedVec p g u]
  exact (smul_ne_zero_iff_ne _).mpr (vec_ne p u)

theorem move_eq (p : ℕ) [Fact p.Prime] (g : Fin 12) (u : ℕ) :
    reduce p (enum g).val • point p u =
      Projectivization.mk (ZMod p) (movedVec p g.val u) (moved_ne p g u) := by
  rw [point, Projectivization.smul_mk]
  congr 1
  exact smul_vec_eq_movedVec p g u

end Capacity.EffectivePlanes
