import Capacity.Halting
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Rational lower estimates of the exponential. The argument may vary with
the stage, as it does at the endpoints of a refining Gaussian quadrature. -/

namespace Networks.Enum

open Capacity Filter
open scoped Topology

private def expPower (q : QCode) (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (1, 0, 0) (fun _ z => QCode.mul z q) n

private theorem expPower_val (q : QCode) (n : ℕ) :
    (expPower q n).val = q.val ^ n := by
  induction n with
  | zero => norm_num [expPower, QCode.val]
  | succ n ih =>
    change (QCode.mul (expPower q n) q).val = _
    rw [QCode.val_mul, ih, pow_succ]

private theorem expPower_comp : Computable₂ expPower :=
  Computable₂.mk (Computable.nat_rec (h := fun p : QCode × ℕ => fun s : ℕ × QCode =>
    QCode.mul s.2 p.1) Computable.snd (Computable.const (1, 0, 0))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst)).to₂)

private def expBase (p : QCode × ℕ) : QCode :=
  QCode.add (1, 0, 0) (QCode.mul p.1 (1, 0, p.2))

private theorem expBase_comp : Computable expBase :=
  QCode.add_comp.comp (Computable.const (1, 0, 0))
    (QCode.mul_comp.comp Computable.fst
      ((Computable.const 1).pair ((Computable.const 0).pair Computable.snd)))

private def expClip (x : QCode) : QCode :=
  cond (decide (x.val < QCode.val (0, 0, 0))) (0, 0, 0) x

private theorem expClip_comp : Computable expClip :=
  Computable.cond (QCode.lt_comp.comp Computable.id (Computable.const (0, 0, 0)))
    (Computable.const (0, 0, 0)) Computable.id

private theorem expClip_val (x : QCode) :
    ((expClip x).val : ℝ) = max 0 (x.val : ℝ) := by
  have hz : QCode.val (0, 0, 0) = 0 := by norm_num [QCode.val]
  by_cases h : x.val < 0
  · simp [expClip, hz, h, max_eq_left (show (x.val : ℝ) ≤ 0 by exact_mod_cast h.le)]
  · simp [expClip, hz, h, max_eq_right (show (0 : ℝ) ≤ x.val by exact_mod_cast le_of_not_gt h)]

/-- Stage k uses k+1 factors, including at the initial stage. -/
def gaussExp (p : QCode × ℕ) : QCode :=
  expPower (expClip (expBase p)) (p.2 + 1)

theorem gaussExp_comp : Computable gaussExp :=
  expPower_comp.comp (expClip_comp.comp expBase_comp) (Computable.succ.comp Computable.snd)

private theorem gaussExp_val (x : QCode) (k : ℕ) :
    ((gaussExp (x,k)).val : ℝ) =
      max 0 (1 + (x.val : ℝ) / ↑(k + 1 : ℕ)) ^ (k + 1) := by
  rw [gaussExp, expPower_val, Rat.cast_pow, expClip_val, expBase, QCode.val_add, QCode.val_mul]
  simp only [Rat.cast_add, Rat.cast_mul]
  norm_num [QCode.val, div_eq_mul_inv]

theorem gaussExp_spec (x : QCode) (k : ℕ) :
    0 ≤ (gaussExp (x,k)).val ∧ ((gaussExp (x,k)).val : ℝ) ≤ Real.exp (x.val : ℝ) := by
  constructor
  · rw [← Rat.cast_nonneg (K := ℝ), gaussExp_val]
    exact pow_nonneg (le_max_left _ _) _
  · rw [gaussExp_val]
    let t : ℝ := x.val / ↑(k + 1 : ℕ)
    have ht : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
    calc
      _ ≤ Real.exp t ^ (k+1) :=
        pow_le_pow_left₀ (le_max_left _ _) (max_le (Real.exp_pos t).le ht) _
      _ = Real.exp (x.val : ℝ) := by
        rw [← Real.exp_nat_mul, show ↑(k+1 : ℕ) * t = (x.val : ℝ) from
          mul_div_cancel₀ _ (by positivity)]

theorem tendsto_gaussExp {q : ℕ → QCode} {x : ℝ}
    (h : Tendsto (fun k : ℕ => ((q k).val : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun k : ℕ => ((gaussExp (q k,k)).val : ℝ)) atTop (𝓝 (Real.exp x)) := by
  let g (n : ℕ) : ℝ := (q (n-1)).val / (n : ℝ)
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact h.congr (by
      intro k
      simp only [g, Nat.add_sub_cancel]
      exact (mul_div_cancel₀ _ (by positivity)).symm)
  have hd : Tendsto (fun k : ℕ => ((q k).val : ℝ) / ↑(k + 1 : ℕ)) atTop (𝓝 0) :=
    h.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply ((Real.tendsto_one_add_pow_exp_of_tendsto hg).comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards [hd.eventually_const_le (show (-1 : ℝ) < 0 by norm_num)] with k hk
  simp only [Function.comp_apply, g, Nat.add_sub_cancel, gaussExp_val]
  rw [max_eq_right (by linarith)]

end Networks.Enum
