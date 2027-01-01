import Capacity.Halting
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Computability.Primrec.List

/-!
Rational lower approximations to the normalizing constant of the standard
Gaussian density. The Wallis product bounds give a rational upper bound
`P / Q` for `2 * π`. Rounding `√(P * Q)` down and dividing by `P` gives
the desired lower bound with a rounding loss of at most `1 / P`.
-/
namespace Networks.Enum

open Capacity Filter
open scoped Real Topology

private def wallisPair (k : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1,1)
    (fun j p => (p.1 * (2*j+2) * (2*j+2), p.2 * (2*j+1) * (2*j+3))) k

private theorem wallisPair_comp : Computable wallisPair := by
  have twoj : Computable (fun p : ℕ × ℕ × ℕ × ℕ => 2 * p.2.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.fst.comp Computable.snd)
  have f (m : ℕ) := Primrec.nat_add.to_comp.comp twoj (Computable.const m)
  have x : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have y : Computable (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec (h := fun _ p =>
    (p.2.1 * (2*p.1+2) * (2*p.1+2), p.2.2 * (2*p.1+1) * (2*p.1+3)))
    Computable.id (Computable.const (1,1))
    ((Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp x (f 2)) (f 2)).pair
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp y (f 1)) (f 3))).to₂

private theorem wallisPair_pos (k : ℕ) : 0 < (wallisPair k).1 ∧ 0 < (wallisPair k).2 := by
  induction k with
  | zero => exact ⟨Nat.one_pos, Nat.one_pos⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih
    change 0 < (wallisPair k).1 * (2*k+2) * (2*k+2) ∧
      0 < (wallisPair k).2 * (2*k+1) * (2*k+3)
    constructor <;> positivity

private theorem wallisPair_val (k : ℕ) :
    (↑(wallisPair k).1 : ℝ) / ↑(wallisPair k).2 = Real.Wallis.W k := by
  induction k with
  | zero => norm_num [wallisPair, Real.Wallis.W]
  | succ k ih =>
    rw [Real.Wallis.W_succ, ← ih]
    change (↑((wallisPair k).1 * (2*k+2) * (2*k+2)) : ℝ) /
      ↑((wallisPair k).2 * (2*k+1) * (2*k+3)) = _
    push_cast
    rw [← div_mul_div_comm, ← div_mul_div_comm, mul_assoc]

private def wallisP (k : ℕ) := (wallisPair k).1 * (4 * (2*k+2))
private def wallisQ (k : ℕ) := (wallisPair k).2 * (2*k+1)

private theorem wallisP_ge (k : ℕ) : k+1 ≤ wallisP k := by
  have h := (wallisPair_pos k).1
  unfold wallisP
  exact le_trans (by omega : k+1 ≤ 4 * (2*k+2)) (Nat.le_mul_of_pos_left _ h)

private theorem wallisP_pos (k : ℕ) : 0 < wallisP k :=
  lt_of_lt_of_le (Nat.succ_pos k) (wallisP_ge k)

private theorem wallisRatio (k : ℕ) :
    (wallisP k : ℝ) / wallisQ k =
      Real.Wallis.W k * (4 * (2*k+2) / (2*k+1)) := by
  unfold wallisP wallisQ
  rw [← wallisPair_val, div_mul_div_comm]
  push_cast
  rfl

private theorem two_pi_le (k : ℕ) :
    2 * π ≤ (wallisP k : ℝ) / wallisQ k := by
  rw [wallisRatio]
  have h := Real.Wallis.le_W k
  field_simp at h ⊢
  linarith

private theorem tendsto_wallisRatio :
    Tendsto (fun k : ℕ => (wallisP k : ℝ) / wallisQ k) atTop (𝓝 (2*π)) := by
  have h : Tendsto (fun k : ℕ => 1 / (2*(k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have t := Real.Wallis.tendsto_W_nhds_pi_div_two.mul ((h.const_add 1).const_mul 4)
  rw [show π / 2 * (4 * (1 + 0)) = 2*π by ring] at t
  apply t.congr'
  filter_upwards with k
  rw [wallisRatio]
  field_simp
  ring

/-- An integer square root of the product of the numerator and denominator
gives a computable lower estimate of the reciprocal square root. -/
def gaussNormal (k : ℕ) : QCode :=
  (Nat.sqrt (wallisQ k * wallisP k), 0, wallisP k - 1)

theorem gaussNormal_comp : Computable gaussNormal := by
  have d : Computable (fun k : ℕ => 2*k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id
  have hp : Computable wallisP := Primrec.nat_mul.to_comp.comp (Computable.fst.comp wallisPair_comp)
    (Primrec.nat_mul.to_comp.comp (Computable.const 4)
      (Primrec.nat_add.to_comp.comp d (Computable.const 2)))
  have hq : Computable wallisQ := Primrec.nat_mul.to_comp.comp (Computable.snd.comp wallisPair_comp)
    (Primrec.nat_add.to_comp.comp d (Computable.const 1))
  exact (Primrec.nat_sqrt.to_comp.comp (Primrec.nat_mul.to_comp.comp hq hp)).pair
    ((Computable.const 0).pair (Computable.pred.comp hp))

private theorem gaussNormal_val (k : ℕ) :
    ((gaussNormal k).val : ℝ) = (Nat.sqrt (wallisQ k * wallisP k) : ℝ) / wallisP k := by
  simp only [gaussNormal, QCode.val, Nat.cast_zero, sub_zero, ← Nat.cast_add_one,
    Nat.sub_add_cancel (wallisP_pos k), Rat.cast_div, Rat.cast_natCast]

private theorem gaussNormal_bounds (k : ℕ) :
    ((gaussNormal k).val : ℝ) ≤ (Real.sqrt ((wallisP k : ℝ) / wallisQ k))⁻¹ ∧
    (Real.sqrt ((wallisP k : ℝ) / wallisQ k))⁻¹ - 1 / wallisP k ≤
      ((gaussNormal k).val : ℝ) := by
  have hp : 0 < (wallisP k : ℝ) := by exact_mod_cast wallisP_pos k
  have hx : (Real.sqrt ((wallisP k : ℝ) / wallisQ k))⁻¹ =
      Real.sqrt (↑(wallisQ k * wallisP k) : ℝ) / wallisP k := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div hp.le, inv_div,
      mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]
  rw [gaussNormal_val, hx, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt hp.le,
    div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr Real.real_sqrt_le_nat_sqrt_succ) hp.le⟩

theorem gaussNormal_spec (k : ℕ) :
    0 ≤ (gaussNormal k).val ∧ ((gaussNormal k).val : ℝ) ≤ (Real.sqrt (2*π))⁻¹ := by
  constructor
  · rw [← Rat.cast_nonneg (K := ℝ), gaussNormal_val]
    positivity
  · apply (gaussNormal_bounds k).1.trans
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (two_pi_le k))

theorem tendsto_gaussNormal :
    Tendsto (fun k : ℕ => ((gaussNormal k).val : ℝ)) atTop (𝓝 (Real.sqrt (2*π))⁻¹) := by
  have hp : Tendsto (fun k => (wallisP k : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (wallisP_ge k)) tendsto_id
  have ht := tendsto_wallisRatio.sqrt.inv₀ (by positivity)
  have hs := ht.sub (tendsto_const_nhds.div_atTop hp (a := (1 : ℝ)))
  rw [sub_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht
    (fun k => (gaussNormal_bounds k).2) (fun k => (gaussNormal_bounds k).1)

end Networks.Enum
