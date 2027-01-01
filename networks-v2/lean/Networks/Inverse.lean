import Networks.Digits
import Networks.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Effective inversion of the parity capacity

The input and output are rational Cauchy names with error at most `2⁻ⁿ`.
The theorem concerns each real individually. The program can contain
fixed natural bounds chosen for that real. It computes the Taylor sums
by rational arithmetic at every requested precision.
-/

noncomputable section

namespace Networks

open Capacity

namespace IsComputableReal

variable {x y : ℝ}

/-- A fixed error factor can be removed by shifting the requested precision. -/
theorem of_bound {q : ℕ → QCode} (hq : Computable q) (C : ℝ)
    (h : ∀ n : ℕ, |((q n).val : ℝ) - x| ≤ C * (1/2 : ℝ)^n) :
    IsComputableReal x := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨fun n => q (n + k), hq.comp (Primrec.nat_add.to_comp.comp
    Computable.id (Computable.const k)), fun n => (h (n + k)).trans ?_⟩
  have hc : C * (1/2 : ℝ)^k ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact hk.le
  rw [pow_add, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hc

theorem ratCast (r : ℚ) : IsComputableReal (r : ℝ) := by
  obtain ⟨a, ha⟩ := QCode.surjective_val r
  exact ⟨_, Computable.const a, fun n => by rw [ha, sub_self, abs_zero]; positivity⟩

theorem natCast (n : ℕ) : IsComputableReal (n : ℝ) := by
  simpa using ratCast n

theorem zero : IsComputableReal 0 := by simpa using natCast 0
theorem one : IsComputableReal 1 := by simpa using natCast 1
theorem two : IsComputableReal 2 := by simpa using natCast 2

theorem add (hx : IsComputableReal x) (hy : IsComputableReal y) : IsComputableReal (x + y) := by
  obtain ⟨q, hq, eq⟩ := hx
  obtain ⟨s, hs, es⟩ := hy
  refine of_bound (QCode.add_comp.comp hq hs) 2 fun n => ?_
  rw [QCode.val_add, Rat.cast_add, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (eq n) (es n))

theorem mul (hx : IsComputableReal x) (hy : IsComputableReal y) : IsComputableReal (x * y) := by
  obtain ⟨q, hq, eq⟩ := hx
  obtain ⟨s, hs, es⟩ := hy
  refine of_bound (QCode.mul_comp.comp hq hs) (|x| + 1 + |y|) fun n => ?_
  have hq' : |((q n).val : ℝ)| ≤ |x| + 1 := by
    have hu : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [abs_sub_abs_le_abs_sub ((q n).val : ℝ) x, eq n]
  rw [QCode.val_mul, Rat.cast_mul, show ((q n).val : ℝ) * (s n).val - x * y =
    ((q n).val : ℝ) * ((s n).val - y) + y * ((q n).val - x) by ring, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hq' (es n) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (eq n) (abs_nonneg _))

theorem neg (hx : IsComputableReal x) : IsComputableReal (-x) := by
  simpa using (ratCast (-1)).mul hx

theorem sub (hx : IsComputableReal x) (hy : IsComputableReal y) : IsComputableReal (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem pow (hx : IsComputableReal x) (n : ℕ) : IsComputableReal (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem half (hx : IsComputableReal x) : IsComputableReal (x / 2) := by
  simpa [div_eq_mul_inv] using hx.mul (ratCast (1/2))

section Taylor

open Finset

private def qpow (a : QCode) : ℕ → QCode
  | 0 => (1, 0, 0)
  | n + 1 => QCode.mul (qpow a n) a

private theorem qpow_comp : Computable₂ qpow := by
  have step : Computable₂ (fun p : QCode × ℕ => fun s : ℕ × QCode =>
      QCode.mul s.2 p.1) :=
    Computable₂.mk (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (1, 0, 0)) step).of_eq fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun q => QCode.mul q p.1) ih

private theorem qpow_val (a : QCode) (n : ℕ) : (qpow a n).val = a.val ^ n := by
  induction n with
  | zero => norm_num [qpow, QCode.val]
  | succ n ih => rw [qpow, QCode.val_mul, ih, pow_succ]

private theorem factorial_comp : Computable Nat.factorial := by
  have step : Computable₂ (fun _ : ℕ => fun s : ℕ × ℕ => (s.1 + 1) * s.2) :=
    Computable₂.mk (Primrec.nat_mul.to_comp.comp
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))
  refine (Computable.nat_rec Computable.id (Computable.const 1) step).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v => (n + 1) * v) ih

/-- Rational polynomials of the form `∑ x^(e i) / d i`. -/
private def partialSum (e d : ℕ → ℕ) (a : QCode) : ℕ → QCode
  | 0 => (0, 0, 0)
  | n + 1 => QCode.add (partialSum e d a n) (QCode.mul (qpow a (e n)) (1, 0, d n - 1))

private theorem partialSum_comp {e d : ℕ → ℕ} (he : Computable e) (hd : Computable d) :
    Computable₂ (partialSum e d) := by
  have step : Computable₂ (fun p : QCode × ℕ => fun s : ℕ × QCode =>
      QCode.add s.2 (QCode.mul (qpow p.1 (e s.1)) (1, 0, d s.1 - 1))) :=
    Computable₂.mk (QCode.add_comp.comp (Computable.snd.comp Computable.snd)
      (QCode.mul_comp.comp
        (qpow_comp.comp (Computable.fst.comp Computable.fst)
          (he.comp (Computable.fst.comp Computable.snd)))
        ((Computable.const 1).pair ((Computable.const 0).pair
          (Computable.pred.comp (hd.comp (Computable.fst.comp Computable.snd)))))))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (0, 0, 0)) step).of_eq fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun q =>
      QCode.add q (QCode.mul (qpow p.1 (e n)) (1, 0, d n - 1))) ih

private theorem partialSum_val {e d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (a : QCode) (n : ℕ) :
    ((partialSum e d a n).val : ℝ) =
      ∑ i ∈ range n, ((a.val : ℝ) ^ e i) / (d i : ℝ) := by
  induction n with
  | zero => simp [partialSum, QCode.val]
  | succ n ih =>
    have h : QCode.val (1, 0, d n - 1) = 1 / (d n : ℚ) := by
      simp only [QCode.val, Nat.cast_one, Nat.cast_zero, sub_zero, ← Nat.cast_add_one,
        Nat.sub_add_cancel (hd n)]
    rw [partialSum, QCode.val_add, Rat.cast_add, ih, QCode.val_mul, qpow_val,
      h, sum_range_succ]
    simp [div_eq_mul_inv]

/-- A geometric remainder at rational points and differentiability at the
input suffice. All the choices of bounds precede the precision argument.
The algorithm evaluates a single rational polynomial for each request. -/
private theorem of_series {f : ℝ → ℝ} {e d : ℕ → ℕ} {r C : ℝ}
    (hx : IsComputableReal x) (hxr : |x| < r) (hr : r < 1)
    (hf : DifferentiableAt ℝ f x)
    (he : Computable e) (hd : Computable d) (hdpos : ∀ i, 0 < d i) (hC : 0 ≤ C)
    (hseries : ∀ y : ℝ, |y| ≤ r → ∀ n : ℕ, 0 < n →
      |(∑ i ∈ range n, y ^ e i / (d i : ℝ)) - f y| ≤ C * r^n) :
    IsComputableReal (f x) := by
  obtain ⟨q, hq, eq⟩ := hx
  obtain ⟨D, hD, hdiff⟩ := hf.isBigO_sub.exists_nonneg
  obtain ⟨ε, hε, hclose⟩ := Metric.eventually_nhds_iff.mp hdiff.bound
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hε (sub_pos.mpr hxr))
    (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1/2 by norm_num) hr
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at ha; norm_num at ha
  have hr0 := (abs_nonneg x).trans hxr.le
  let input (n : ℕ) := q (n + k)
  let degree (n : ℕ) := a * (n + 1)
  have hc : Computable input := hq.comp
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const k))
  have hg : Computable degree := Primrec.nat_mul.to_comp.comp (Computable.const a) Computable.succ
  refine of_bound ((partialSum_comp he hd).comp hc hg) (C + D) fun n => ?_
  let y : ℝ := (input n).val
  have herr : |y - x| ≤ (1/2 : ℝ)^n * (1/2 : ℝ)^k := by
    rw [← pow_add]
    exact eq _
  have hsmall : |y - x| < min ε (r - |x|) :=
    (herr.trans (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hk
  have hy : |y| ≤ r := by
    linarith [abs_sub_abs_le_abs_sub y x, (lt_min_iff.mp hsmall).2]
  have hlocal : |f y - f x| ≤ D * |y - x| := by
    simpa only [Real.norm_eq_abs] using hclose (y := y)
      (by rw [Real.dist_eq]; exact (lt_min_iff.mp hsmall).1)
  have hp : r ^ degree n ≤ (1/2 : ℝ)^n := by
    rw [show degree n = a * (n + 1) from rfl, pow_mul, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (ha.le.trans (by norm_num))).trans
      (pow_le_pow_left₀ (by positivity) ha.le n)
  rw [partialSum_val hdpos, add_mul]
  apply (abs_sub_le _ (f y) _).trans
  exact add_le_add ((hseries y hy _ (Nat.mul_pos ha0 (Nat.succ_pos n))).trans
    (mul_le_mul_of_nonneg_left hp hC)) (hlocal.trans (mul_le_mul_of_nonneg_left
      (herr.trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)))) hD))

private theorem exp_small (hx : IsComputableReal x) (h : |x| < 1) :
    IsComputableReal (Real.exp x) := by
  obtain ⟨r, hxr, hr⟩ := exists_between h
  refine of_series hx hxr hr (Real.hasDerivAt_exp x).differentiableAt
    Computable.id factorial_comp Nat.factorial_pos (show (0 : ℝ) ≤ 2 by norm_num) ?_
  intro y hy n hn
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hfac : 1 ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hc : (n.succ : ℝ) / (n.factorial * (n : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity), Nat.cast_succ]
    nlinarith
  rw [abs_sub_comm, mul_comm (2 : ℝ)]
  apply (Real.exp_bound (hy.trans hr.le) hn).trans
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy n) hc (by positivity)
    (pow_nonneg ((abs_nonneg _).trans hy) _)

private theorem log_small (hx : IsComputableReal x) (h : |x| < 1) :
    IsComputableReal (Real.log (1 - x)) := by
  obtain ⟨r, hxr, hr⟩ := exists_between h
  have hdiff : DifferentiableAt ℝ (fun y : ℝ => -Real.log (1 - y)) x :=
    ((differentiableAt_id.const_sub 1).log
      (sub_ne_zero.mpr ((le_abs_self x).trans_lt h).ne')).neg
  rw [← neg_neg (Real.log (1 - x))]
  apply IsComputableReal.neg
  refine of_series (f := fun y => -Real.log (1 - y)) hx hxr hr hdiff Computable.succ Computable.succ
    Nat.succ_pos (show (0 : ℝ) ≤ (1 - r)⁻¹ from inv_nonneg.mpr (sub_nonneg.mpr hr.le)) ?_
  intro y hy n _
  simp only [Nat.cast_succ, sub_neg_eq_add]
  apply (Real.abs_log_sub_add_sum_range_le (hy.trans_lt hr) n).trans
  rw [mul_comm (1 - r)⁻¹, ← div_eq_mul_inv, pow_succ]
  apply div_le_div₀ (pow_nonneg ((abs_nonneg _).trans hy) _) _ (sub_pos.mpr hr) (sub_le_sub_left hy _)
  exact (mul_le_of_le_one_right (by positivity) (hy.trans hr.le)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hy n)

end Taylor

/-- Range reduction followed by the exponential series. -/
theorem exp (hx : IsComputableReal x) : IsComputableReal (Real.exp x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hn0 := (abs_nonneg x).trans_lt hn
  have hxn : IsComputableReal (x / (n : ℝ)) := by
    simpa [div_eq_mul_inv] using hx.mul (ratCast (n : ℚ)⁻¹)
  have hlt : |x / (n : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, one_mul]
    exact hn
  have h := (exp_small hxn hlt).pow n
  rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne'] at h

theorem log_two : IsComputableReal (Real.log 2) := by
  have h : IsComputableReal (1 / 2) := one.half
  have h' := (log_small h (by norm_num)).neg
  rwa [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at h'

/-- Rescale to `0 < x/2^n < 1` and use the series for `log (1 - y)`. -/
theorem log (hx : IsComputableReal x) (h : 0 < x) : IsComputableReal (Real.log x) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  have hxn : IsComputableReal (x / (2 : ℝ)^n) := by
    simpa [div_eq_mul_inv] using hx.mul (ratCast ((2 : ℚ)^n)⁻¹)
  have hlt : |1 - x / (2 : ℝ)^n| < 1 := by
    have hu : x / (2 : ℝ)^n < 1 := (div_lt_one (by positivity)).mpr hn
    rw [abs_of_pos (sub_pos.mpr hu)]
    exact sub_lt_self _ (by positivity)
  have ht := (log_small (one.sub hxn) hlt).add ((natCast n).mul log_two)
  rwa [sub_sub_cancel, Real.log_div h.ne' (by positivity), Real.log_pow,
    sub_add_cancel] at ht

theorem inv_of_pos (hx : IsComputableReal x) (h : 0 < x) : IsComputableReal x⁻¹ := by
  have hc := (hx.log h).neg.exp
  rwa [Real.exp_neg, Real.exp_log h] at hc

theorem inv (hx : IsComputableReal x) (h : x ≠ 0) : IsComputableReal x⁻¹ := by
  rcases h.lt_or_gt with hn | hp
  · simpa using (hx.neg.inv_of_pos (neg_pos.mpr hn)).neg
  · exact hx.inv_of_pos hp

theorem div (hx : IsComputableReal x) (hy : IsComputableReal y) (h : y ≠ 0) :
    IsComputableReal (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv h)

end IsComputableReal

namespace Parity

open IsComputableReal

theorem d_computable : IsComputableReal d := log_two.half

theorem S_computable (m k : ℕ) : IsComputableReal (S m k) :=
  ((two.mul (natCast m)).mul (natCast k)).mul d_computable

theorem g_computable (k : ℕ) : IsComputableReal (g k) := two.pow k

theorem h_computable : IsComputableReal h := by simpa [h] using ratCast (1/4)

/-- The fresh payload determines its input power, since `h = 1/4`. -/
theorem power_of_f {p : ℝ} (hp : p ≤ 1) (hf : IsComputableReal (f p)) :
    IsComputableReal p := by
  have ha : 0 < 1 + h ^ 2 * (1 - p) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp))
  have hi := one.sub (((two.mul hf).exp.sub one).mul (natCast 16))
  unfold f at hi
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log ha] at hi
  convert hi using 1
  unfold h
  push_cast
  ring

/-- The two formulas give equivalent existence of fast computable names.
No operational coding or attainment hypothesis enters this step. -/
theorem value_computable_iff (m k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d) :
    IsComputableReal (value m k C) ↔ IsComputableReal C := by
  have hp := pStar_mem hC hCd
  have kd := (natCast k).mul d_computable
  constructor
  · intro hv
    have hf := hv.sub (S_computable m k)
    rw [value, add_sub_cancel_left] at hf
    have hc := power_of_f hp.2.le hf
    have hj : IsComputableReal (j k (pStar k C)) :=
      ((one.add (((g_computable k).pow 2).mul hc)).log
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) hp.1))).half
    have hx := kd.sub hj
    rwa [j_pStar, G, sub_sub_cancel] at hx
  · intro hc
    have hc' : IsComputableReal (pStar k C) :=
      ((two.mul (kd.sub hc)).exp.sub one).div ((g_computable k).pow 2)
        (pow_ne_zero _ (g_pos k).ne')
    exact (S_computable m k).add
      ((one.add ((h_computable.pow 2).mul (one.sub hc'))).log
        (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.2.le)))).half

theorem value_not_computable (m k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hCd : C ≤ (k : ℝ) * d)
    (hn : ¬ IsComputableReal C) : ¬ IsComputableReal (value m k C) :=
  mt (value_computable_iff m k hC hCd).mp hn

end Parity
end Networks

#print axioms Networks.Parity.value_not_computable
#print axioms Networks.Parity.value_computable_iff
