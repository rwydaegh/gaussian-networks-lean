import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Defs

/-! A rational two-user channel. The k uses in a word are ordered by
coordinate first, with the time index varying fastest. -/
namespace Capacity

structure Channel where
  d : ℕ
  h11 : Matrix (Fin d) (Fin d) ℚ
  h12 : Matrix (Fin d) (Fin d) ℚ
  h21 : Matrix (Fin d) (Fin d) ℚ
  h22 : Matrix (Fin d) (Fin d) ℚ

noncomputable def Channel.lift (H : Channel) (k : ℕ)
    (M : Matrix (Fin H.d) (Fin H.d) ℚ) :
    Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ :=
  Matrix.of fun i j =>
    let e : Fin (H.d*k) ≃ Fin H.d × Fin k := finProdFinEquiv.symm
    if (e i).2 = (e j).2 then (M (e i).1 (e j).1 : ℝ) else 0

@[simp] theorem Channel.lift_apply (H : Channel) (k : ℕ)
    (M : Matrix (Fin H.d) (Fin H.d) ℚ) (i j : Fin H.d) (u v : Fin k) :
    H.lift k M (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) =
      if u = v then (M i j : ℝ) else 0 := by
  simp only [Channel.lift, Matrix.of_apply, Equiv.symm_apply_apply]

end Capacity
