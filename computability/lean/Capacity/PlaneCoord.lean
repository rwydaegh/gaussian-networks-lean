import Capacity.Projective
import Capacity.SLGenerators

/-! Natural-number coordinates for the three affine charts of the plane
and the twelve integer transvections. -/
noncomputable section
namespace Capacity.EffectivePlanes
open Capacity.Projective Capacity.SLGenerators

def coord (p u k : ℕ) : ℕ :=
  if u < p*p then (if k = 0 then u%p else if k = 1 then u/p else 1)
  else if u < p*p+p then (if k = 0 then u-p*p else if k = 1 then 1 else 0)
  else (if k = 0 then 1 else 0)

def vec (p u : ℕ) : Fin 3 → ZMod p := fun k => coord p u k.val

theorem vec_ne (p u : ℕ) [Fact p.Prime] : vec p u ≠ 0 := by
  intro h
  by_cases hu : u < p*p
  · have := congrFun h 2
    simp [vec, coord, hu] at this
  by_cases hv : u < p*p+p
  · have := congrFun h 1
    simp [vec, coord, hu, hv] at this
  have := congrFun h 0
  simp [vec, coord, hu, hv] at this

def point (p u : ℕ) [Fact p.Prime] : Point p :=
  Projectivization.mk (ZMod p) (vec p u) (vec_ne p u)

def enum : Fin 12 ≃ ↥S :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans card_S)).symm

def label (g : ℕ) : Label :=
  (mem_S.mp (enum ⟨g%12, Nat.mod_lt _ (by decide)⟩).property).choose

theorem label_eq (g : Fin 12) : generator ℤ (label g.val) = (enum g).val := by
  unfold label
  have hg : (⟨g.val%12, Nat.mod_lt _ (by decide)⟩ : Fin 12) = g :=
    Fin.ext (Nat.mod_eq_of_lt g.isLt)
  refine (mem_S.mp (enum ⟨g.val%12, Nat.mod_lt _ (by decide)⟩).property).choose_spec.trans ?_
  exact congrArg (fun i => (enum i).val) hg

def move (p g u k : ℕ) : ℕ :=
  coord p u k + (if k = (label g).1.val.1.val then
    (if (label g).2 then 1 else p-1) * coord p u (label g).1.val.2.val else 0)

def movedVec (p g u : ℕ) : Fin 3 → ZMod p := fun k => move p g u k.val

end Capacity.EffectivePlanes
