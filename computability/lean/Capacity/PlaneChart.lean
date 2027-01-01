import Capacity.PlaneCoord

/-! Explicit indexing of the projective plane by its normalized representatives. -/

namespace Capacity.EffectivePlanes

open Capacity.Projective

private theorem point_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun u : Fin (size p) => point p u.val) := by
  intro u v huv
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff (ZMod p) _ _ (vec_ne p u.val) (vec_ne p v.val)).mp huv
  have relation (j : Fin 3) : (c : ZMod p) * vec p v.val j = vec p u.val j := by
    change (c • vec p v.val) j = _
    exact congrFun hc j
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have liftEq {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb]
      using congrArg ZMod.val h
  apply Fin.ext
  by_cases hu : u.val < p * p
  · have hv : v.val < p * p := by
      by_contra hv
      have h := relation 2
      simp [vec, coord, hu, hv] at h
    have hc1 : (c : ZMod p) = 1 := by
      simpa [vec, coord, hu, hv] using relation 2
    have hmod : v.val % p = u.val % p :=
      liftEq (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
        (by simpa [vec, coord, hu, hv, hc1] using relation 0)
    have hdiv : v.val / p = u.val / p :=
      liftEq ((Nat.div_lt_iff_lt_mul hp).2 hv) ((Nat.div_lt_iff_lt_mul hp).2 hu)
        (by simpa [vec, coord, hu, hv, hc1] using relation 1)
    calc
      u.val = u.val % p + p * (u.val / p) := (Nat.mod_add_div _ _).symm
      _ = v.val % p + p * (v.val / p) := by rw [hmod, hdiv]
      _ = v.val := Nat.mod_add_div _ _
  · have hv : ¬v.val < p * p := by
      intro hv
      have h := relation 2
      simp [vec, coord, hu, hv] at h
    by_cases hu' : u.val < p * p + p
    · have hv' : v.val < p * p + p := by
        by_contra hv'
        have h := relation 1
        simp [vec, coord, hu, hv, hu', hv'] at h
      have hc1 : (c : ZMod p) = 1 := by
        simpa [vec, coord, hu, hv, hu', hv'] using relation 1
      have hoffset : v.val - p * p = u.val - p * p :=
        liftEq (by omega) (by omega)
          (by simpa [vec, coord, hu, hv, hu', hv', hc1] using relation 0)
      omega
    · have hv' : ¬v.val < p * p + p := by
        intro hv'
        have h := relation 1
        simp [vec, coord, hu, hv, hu', hv'] at h
      have huMax : u.val < p * p + p + 1 := by simpa [size, pow_two] using u.isLt
      have hvMax : v.val < p * p + p + 1 := by simpa [size, pow_two] using v.isLt
      omega

/-- Index the projective points by their representatives in the three coordinate charts. -/
noncomputable def chart (p : ℕ) [Fact p.Prime] : Fin (size p) ≃ Point p := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : Fintype (Point p) := Fintype.ofFinite _
  refine Equiv.ofBijective (fun u : Fin (size p) => point p u.val) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨point_injective p, (Fintype.card_fin _).trans
    ((card_point p).symm.trans Nat.card_eq_fintype_card)⟩

@[simp] theorem chart_apply (p : ℕ) [Fact p.Prime] (u : Fin (size p)) :
    chart p u = point p u.val := rfl

end Capacity.EffectivePlanes
