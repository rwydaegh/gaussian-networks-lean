import Networks.MatrixTruncateTypes
import Mathlib.Analysis.SpecificLimits.Normed

/-! Truncated supporting gaps for grouped digits, and the scalar error iteration. -/

noncomputable section

namespace Networks.MatrixTruncate

open Filter
open scoped BigOperators Topology Classical

variable {d k n : ℕ}

def dot (s x : Fin d → ℝ) : ℝ := ∑ j, s j * x j

def l1 (s : Fin d → ℝ) : ℝ := ∑ j, |s j|

theorem l1_nonneg (s : Fin d → ℝ) : 0 ≤ l1 s := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_dot_le (s x : Fin d → ℝ) (B : ℝ) (hx : ∀ j, |x j| ≤ B) :
    |dot s x| ≤ l1 s * B := by
  calc
    _ ≤ ∑ j, |s j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [l1, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/-- The gap to the supporting hyperplane in units of the cube's side length. -/
def gap (s : Fin d → ℝ) (H : ℝ) (w : Word d k n) : ℝ := base k ^ n * (H - dot s (lower w))

/-- Scale the manuscript's truncation interval by the size of the direction.
This formulation also handles the zero direction. -/
def trunc (s : Fin d → ℝ) (H : ℝ) (w : Word d k n) : ℝ :=
  max (-l1 s) (min (l1 s) (gap s H w))

theorem abs_trunc_le (s : Fin d → ℝ) (H : ℝ) (w : Word d k n) : |trunc s H w| ≤ l1 s := by
  rw [abs_le, trunc]
  exact ⟨le_max_left _ _, max_le (by linarith [l1_nonneg s]) (min_le_left _ _)⟩

@[simp] theorem trunc_empty (s : Fin d → ℝ) (H : ℝ) (hH : |H| ≤ l1 s) (w : Word d k 0) :
    trunc s H w = H := by
  have h := abs_le.mp hH
  simp [trunc, gap, dot, min_eq_right h.2, max_eq_right h.1]

private theorem base_pow_mul_inv_pow (k n : ℕ) :
    base k ^ n * (base k)⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ (base_pos k).ne', one_pow]

private theorem gap_succ (s : Fin d → ℝ) (H : ℝ) (w : Word d k (n + 1)) :
    gap s H w = base k * gap s H (prefixWord w) - dot s (fun j => (last w j : ℝ)) := by
  have hd : dot s (lower w) = dot s (lower (prefixWord w)) +
      (base k)⁻¹ ^ (n + 1) * dot s (fun j => (last w j : ℝ)) := by
    simp only [dot, lower_succ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold gap
  rw [hd, sub_add_eq_sub_sub, mul_sub, ← mul_assoc, base_pow_mul_inv_pow, one_mul,
    pow_succ]
  ring

private theorem gap_ge_neg {s : Fin d → ℝ} {H : ℝ} {w : Word d k n} {p : Fin d → ℝ}
    (hp : InCube w p) (hH : dot s p ≤ H) : -l1 s ≤ gap s H w := by
  have hx (j : Fin d) : |p j - lower w j| ≤ (base k)⁻¹ ^ n := by
    have h := hp j
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2]
  have he : dot s (fun j => p j - lower w j) = dot s p - dot s (lower w) := by
    simp only [dot, mul_sub, Finset.sum_sub_distrib]
  have h := abs_dot_le s _ _ hx
  rw [he] at h
  have hlow : -(l1 s * (base k)⁻¹ ^ n) ≤ H - dot s (lower w) := by
    linarith [(abs_le.mp h).1]
  have hm := mul_le_mul_of_nonneg_left hlow (pow_nonneg (base_pos k).le n)
  calc
    -l1 s = base k ^ n * -(l1 s * (base k)⁻¹ ^ n) := by
      calc
        _ = -(l1 s * (base k ^ n * (base k)⁻¹ ^ n)) := by rw [base_pow_mul_inv_pow, mul_one]
        _ = _ := by ring
    _ ≤ gap s H w := hm

private theorem dot_last_le (s : Fin d → ℝ) (w : Word d k (n + 1)) :
    dot s (fun j => (last w j : ℝ)) ≤ l1 s * (base k - 1) := by
  refine le_abs_self _ |>.trans (abs_dot_le s _ _ fun j => ?_)
  have hj : (last w j).val + 1 ≤ 2 ^ k := (last w j).isLt
  have hm : (last w j : ℝ) + 1 ≤ base k := by
    rw [← base_cast]
    exact_mod_cast hj
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

private theorem trunc_step (s : Fin d → ℝ) (H : ℝ) (w : Word d k (n + 1))
    (hparent : -l1 s ≤ gap s H (prefixWord w)) (hchild : -l1 s ≤ gap s H w) :
    dot s (fun j => (last w j : ℝ)) + trunc s H w ≤ base k * trunc s H (prefixWord w) := by
  have hl := l1_nonneg s
  have hc : trunc s H w ≤ gap s H w := max_le hchild (min_le_right _ _)
  by_cases hw : gap s H (prefixWord w) ≤ l1 s
  · have he : trunc s H (prefixWord w) = gap s H (prefixWord w) := by
      simp [trunc, min_eq_right hw, max_eq_right hparent]
    rw [he]
    linarith [gap_succ s H w]
  · have he : trunc s H (prefixWord w) = l1 s := by
      have hh : -l1 s ≤ l1 s := by linarith
      simp [trunc, min_eq_left (le_of_lt (lt_of_not_ge hw)), max_eq_right hh]
    rw [he]
    have hb := (abs_le.mp (abs_trunc_le s H w)).2
    linarith [dot_last_le s w]

private theorem trunc_step_forbidden (s : Fin d → ℝ) (H : ℝ) (w : Word d k (n + 1)) :
    dot s (fun j => (last w j : ℝ)) + trunc s H w ≤
      base k * trunc s H (prefixWord w) + 2 * base k * l1 s := by
  have hchild := (abs_le.mp (abs_trunc_le s H w)).2
  have hparent := (abs_le.mp (abs_trunc_le s H (prefixWord w))).1
  have hl := mul_le_mul_of_nonneg_left hparent (base_pos k).le
  linarith [dot_last_le s w]

def digitContribution (μ : ∀ n, Word d k (n + 1) → ℝ) (n : ℕ) (j : Fin d) : ℝ :=
  ∑ w, (last w j : ℝ) * μ n w

/-- Scalar consequences of the level, forbidden-word, transport and digit
estimates. Each mass is normalized by the original ambient dimension. -/
structure LevelEstimates (W : ∀ n, Word d k n → Prop) (f : ℕ → Fin d → ℝ)
    (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ) : Prop where
  mass_nonneg : ∀ n w, 0 ≤ μ n w
  mass_le_one : ∀ n, ∑ w, μ n w ≤ 1
  value_nonneg : ∀ n j, 0 ≤ f n j
  value_le_one : ∀ n j, f n j ≤ 1
  forbidden : ∀ n, (∑ w, if W (n + 1) w then 0 else μ n w) ≤ e n
  transport : ∀ n, (∑ w, |μ n w - 2 * ∑ a, μ (n + 1) (append w a)|) ≤ e n
  digits : ∀ n j, |base k * f n j - digitContribution μ n j - 2 * f (n + 1) j| ≤ e n

namespace LevelEstimates

variable {W : ∀ n, Word d k n → Prop} {f : ℕ → Fin d → ℝ}
  {μ : ∀ n, Word d k (n + 1) → ℝ} {e : ℕ → ℝ}

theorem error_nonneg (h : LevelEstimates W f μ e) (n : ℕ) : 0 ≤ e n :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (h.transport n)

end LevelEstimates

/-- A potential at level `n` uses its words with the last digit omitted. -/
def potential (s : Fin d → ℝ) (H : ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ w, trunc s H (prefixWord w) * μ n w

private theorem abs_potential_le {W : ∀ n, Word d k n → Prop} {f : ℕ → Fin d → ℝ}
    {μ : ∀ n, Word d k (n + 1) → ℝ} {e : ℕ → ℝ}
    (h : LevelEstimates W f μ e) (s : Fin d → ℝ) (H : ℝ) (n : ℕ) :
    |potential s H μ n| ≤ l1 s := by
  calc
    _ ≤ ∑ w : Word d k (n + 1), |trunc s H (prefixWord w) * μ n w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, l1 s * μ n w := by
      exact Finset.sum_le_sum fun w _ => by
        rw [abs_mul, abs_of_nonneg (h.mass_nonneg n w)]
        exact mul_le_mul_of_nonneg_right (abs_trunc_le s H (prefixWord w)) (h.mass_nonneg n w)
    _ ≤ _ := by
      calc
        _ = l1 s * ∑ w, μ n w := by rw [Finset.mul_sum]
        _ ≤ l1 s * 1 := mul_le_mul_of_nonneg_left (h.mass_le_one n) (l1_nonneg s)
        _ = _ := mul_one _

private theorem potential_succ {μ : ∀ n, Word d k (n + 1) → ℝ}
    (s : Fin d → ℝ) (H : ℝ) (n : ℕ) :
    potential s H μ (n + 1) =
      ∑ w : Word d k (n + 1), trunc s H w * ∑ a, μ (n + 1) (append w a) := by
  unfold potential
  rw [sum_append]
  simp only [prefix_append, Finset.mul_sum]

private theorem dot_digit {μ : ∀ n, Word d k (n + 1) → ℝ} (s : Fin d → ℝ) (n : ℕ) :
    dot s (digitContribution μ n) =
      ∑ w : Word d k (n + 1), dot s (fun j => (last w j : ℝ)) * μ n w := by
  simp only [dot, digitContribution, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact Finset.sum_comm

private theorem potential_zero {μ : ∀ n, Word d k (n + 1) → ℝ}
    (s : Fin d → ℝ) (H : ℝ) (hH : |H| ≤ l1 s) :
    potential s H μ 0 = H * ∑ w, μ 0 w := by
  simp [potential, trunc_empty s H hH, Finset.mul_sum]

private theorem dot_sub (s x y : Fin d → ℝ) :
    dot s (fun j => x j - y j) = dot s x - dot s y := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

private theorem dot_mul (s x : Fin d → ℝ) (c : ℝ) :
    dot s (fun j => c * x j) = c * dot s x := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

namespace LevelEstimates

variable {W : ∀ n, Word d k n → Prop} {f : ℕ → Fin d → ℝ}
  {μ : ∀ n, Word d k (n + 1) → ℝ} {e : ℕ → ℝ}

private theorem weighted_transport (h : LevelEstimates W f μ e) (s : Fin d → ℝ) (H : ℝ) (n : ℕ) :
    |(∑ w : Word d k (n + 1), trunc s H w * μ n w) - 2 * potential s H μ (n + 1)| ≤
      l1 s * e n := by
  let df (w : Word d k (n + 1)) := μ n w - 2 * ∑ a, μ (n + 1) (append w a)
  have he : (∑ w, trunc s H w * df w) =
      (∑ w, trunc s H w * μ n w) - 2 * potential s H μ (n + 1) := by
    simp only [df, mul_sub, Finset.sum_sub_distrib, potential_succ]
    congr 1
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [← he]
  calc
    _ ≤ ∑ w, |trunc s H w * df w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1 s * ∑ w, |df w| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun w _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_trunc_le s H w) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.transport n) (l1_nonneg s)

/-- One step of the truncated potential recurrence, with a single loss for
all forbidden words and a single loss for the transport between levels. -/
theorem potential_step (h : LevelEstimates W f μ e) (s : Fin d → ℝ) (H : ℝ)
    (hprefix : ∀ n (w : Word d k (n + 1)), W (n + 1) w → W n (prefixWord w))
    (hcube : ∀ n (w : Word d k n), W n w → ∃ p, InCube w p ∧ dot s p ≤ H) (n : ℕ) :
    base k * (dot s (f n) - potential s H μ n) ≤
      2 * (dot s (f (n + 1)) - potential s H μ (n + 1)) + (2 * base k + 2) * l1 s * e n := by
  have hpoint (w : Word d k (n + 1)) :
      (dot s (fun j => (last w j : ℝ)) + trunc s H w) * μ n w ≤
        base k * (trunc s H (prefixWord w) * μ n w) +
          2 * base k * l1 s * (if W (n + 1) w then 0 else μ n w) := by
    by_cases hw : W (n + 1) w
    · obtain ⟨p, hp, hpH⟩ := hcube _ w hw
      obtain ⟨q, hq, hqH⟩ := hcube _ (prefixWord w) (hprefix n w hw)
      have ht := trunc_step s H w (gap_ge_neg hq hqH) (gap_ge_neg hp hpH)
      have hm := mul_le_mul_of_nonneg_right ht (h.mass_nonneg n w)
      simp only [ite_eq_left hw, mul_zero, add_zero]
      simpa only [mul_assoc] using hm
    · have hm := mul_le_mul_of_nonneg_right (trunc_step_forbidden s H w) (h.mass_nonneg n w)
      simpa only [ite_eq_right hw, add_mul, mul_assoc] using hm
  have hs : dot s (digitContribution μ n) + ∑ w : Word d k (n + 1), trunc s H w * μ n w ≤
      base k * potential s H μ n + 2 * base k * l1 s * e n := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ => hpoint w
    simp_rw [add_mul] at hsum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← dot_digit, ← Finset.mul_sum,
      ← Finset.mul_sum, ← potential] at hsum
    have hb := mul_le_mul_of_nonneg_left (h.forbidden n)
      (show 0 ≤ 2 * base k * l1 s by have := base_pos k; have := l1_nonneg s; positivity)
    linarith only [hsum, hb]
  have htransport := (abs_le.mp (h.weighted_transport s H n)).1
  have hdigit := abs_dot_le s (fun j => base k * f n j - digitContribution μ n j - 2 * f (n + 1) j)
    (e n) (h.digits n)
  rw [dot_sub, dot_sub, dot_mul, dot_mul] at hdigit
  linarith only [hs, htransport, (abs_le.mp hdigit).2]

end LevelEstimates
/-- Discount a scalar recurrence with bounded terminal values. -/
private theorem discounted_tsum {b L : ℝ} {g e : ℕ → ℝ}
    (hb : 2 < b) (hL : 0 ≤ L) (he : ∀ n, 0 ≤ e n) (hg : ∀ n, g n ≤ 2 * L)
    (hstep : ∀ n, b * g n ≤ 2 * g (n + 1) + (2 * b + 2) * L * e n)
    (hS : Summable (fun n : ℕ => (2 / b) ^ n * e n)) :
    g 0 ≤ 3 * L * ∑' n : ℕ, (2 / b) ^ n * e n := by
  let r : ℝ := 2 / b
  let c (n : ℕ) := r ^ n * e n
  have hb₀ : 0 < b := by linarith
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := (div_lt_iff₀ hb₀).mpr (by simpa using hb)
  have hc : ∀ n, 0 ≤ c n := fun n => mul_nonneg (pow_nonneg hr₀ _) (he n)
  have hscaled (n : ℕ) : g n ≤ r * g (n + 1) + 3 * L * e n := by
    have hbnd : (2 * b + 2) * L * e n ≤ b * (3 * L * e n) := by
      nlinarith only [mul_nonneg (show 0 ≤ b - 2 by linarith) (mul_nonneg hL (he n))]
    calc
      g n = (b * g n) / b := by field_simp
      _ ≤ (2 * g (n + 1) + b * (3 * L * e n)) / b := by
        exact div_le_div_of_nonneg_right ((hstep n).trans (by linarith only [hbnd])) hb₀.le
      _ = _ := by dsimp [r]; field_simp
  have hfinite (N : ℕ) : g 0 ≤ r ^ N * g N + 3 * L * ∑ n ∈ Finset.range N, c n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hm := mul_le_mul_of_nonneg_left (hscaled N) (pow_nonneg hr₀ N)
      rw [Finset.sum_range_succ, pow_succ r]
      dsimp [c]
      linarith only [ih, hm]
  have hbound (N : ℕ) : g 0 ≤ r ^ N * (2 * L) + 3 * L * ∑' n, c n := by
    have h₁ := mul_le_mul_of_nonneg_left (hg N) (pow_nonneg hr₀ N)
    have h₂ := mul_le_mul_of_nonneg_left (hS.sum_le_tsum (Finset.range N) fun n _ => hc n)
      (show 0 ≤ 3 * L by positivity)
    linarith only [hfinite N, h₁, h₂]
  have hlim : Tendsto (fun N : ℕ => r ^ N * (2 * L) + 3 * L * ∑' n, c n)
      atTop (𝓝 (3 * L * ∑' n, c n)) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (2 * L)).add_const (3 * L * ∑' n, c n)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- The support estimate whenever the discounted level errors are summable. -/
theorem support_bound_of_summable
    {W : ∀ n, Word d k n → Prop} {f : ℕ → Fin d → ℝ}
    {μ : ∀ n, Word d k (n + 1) → ℝ} {e : ℕ → ℝ}
    (h : LevelEstimates W f μ e) (hb : 2 < base k) (s R : Fin d → ℝ) (H eRoot : ℝ)
    (hH : |H| ≤ l1 s)
    (hprefix : ∀ n (w : Word d k (n + 1)), W (n + 1) w → W n (prefixWord w))
    (hcube : ∀ n (w : Word d k n), W n w → ∃ p, InCube w p ∧ dot s p ≤ H)
    (hroot : ∀ j, |R j - 2 * f 0 j| ≤ eRoot)
    (hmass : |2 * (∑ w, μ 0 w) - 1| ≤ eRoot)
    (hS : Summable (fun n : ℕ => (2 / base k) ^ n * e n)) :
    dot s R ≤ H + l1 s * (2 * eRoot + 6 * ∑' n : ℕ, (2 / base k) ^ n * e n) := by
  let g (n : ℕ) := dot s (f n) - potential s H μ n
  have hg (n : ℕ) : g n ≤ 2 * l1 s := by
    have hf := (abs_le.mp (abs_dot_le s (f n) 1 fun j => by
      rw [abs_of_nonneg (h.value_nonneg n j)]
      exact h.value_le_one n j)).2
    have ha := (abs_le.mp (abs_potential_le h s H n)).1
    dsimp [g]
    linarith only [hf, ha]
  have hG := discounted_tsum hb (l1_nonneg s) h.error_nonneg hg
    (h.potential_step s H hprefix hcube) hS
  dsimp [g] at hG
  rw [potential_zero s H hH] at hG
  have hd := abs_dot_le s (fun j => R j - 2 * f 0 j) eRoot hroot
  rw [dot_sub, dot_mul] at hd
  have hm : H * (2 * (∑ w, μ 0 w) - 1) ≤ l1 s * eRoot := by
    calc
      _ ≤ |H * (2 * (∑ w, μ 0 w) - 1)| := le_abs_self _
      _ = |H| * |2 * (∑ w, μ 0 w) - 1| := abs_mul _ _
      _ ≤ _ := mul_le_mul hH hmass (abs_nonneg _) (l1_nonneg s)
  linarith only [hG, (abs_le.mp hd).2, hm]

private theorem summable_poly_geometric (p : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * r ^ n) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
  have hp := summable_pow_mul_geometric_of_norm_lt_one p hn
  have hg := summable_geometric_of_lt_one hr hr'
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ p * ((n : ℝ) ^ p * r ^ n + r ^ n)) :=
    (hp.add hg).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have hpow : ((n : ℝ) + 1) ^ p ≤ (2 : ℝ) ^ p * ((n : ℝ) ^ p + 1) := by
    by_cases hn0 : n = 0
    · subst n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p * ((0 : ℝ) ^ p + 1) :=
        le_mul_of_one_le_right (by positivity) (by have := pow_nonneg (show (0 : ℝ) ≤ 0 by rfl) p; linarith)
      simpa using h1.trans h2
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hm : (n : ℝ) + 1 ≤ 2 * n := by linarith
      calc
        _ ≤ ((2 : ℝ) * n) ^ p := pow_le_pow_left₀ (by positivity) hm _
        _ = (2 : ℝ) ^ p * (n : ℝ) ^ p := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ ((2 : ℝ) ^ p * ((n : ℝ) ^ p + 1)) * r ^ n :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hr _)
    _ = _ := by ring

/-- The support error constant obtained from a polynomial majorant of the
level defects. It is independent of the direction and the dimension. -/
def supportConstant (k p : ℕ) (D Croot Clevel : ℝ) : ℝ :=
  2 * Croot + 6 * (Clevel * D ^ 2) *
    ∑' n : ℕ, ((n : ℝ) + 1) ^ p * (2 * D ^ 2 / base k) ^ n

theorem supportConstant_nonneg (k p : ℕ) (D Croot Clevel : ℝ)
    (hroot : 0 ≤ Croot) (hlevel : 0 ≤ Clevel) :
    0 ≤ supportConstant k p D Croot Clevel := by
  unfold supportConstant
  have hbase := base_pos k
  have hs : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ p * (2 * D ^ 2 / base k) ^ n :=
    tsum_nonneg fun n => by positivity
  positivity

/-- Polynomial amplification of the level errors is summable when the base
exceeds twice the square of the norm-error growth factor. -/
theorem support_bound
    {W : ∀ n, Word d k n → Prop} {f : ℕ → Fin d → ℝ}
    {μ : ∀ n, Word d k (n + 1) → ℝ} {e : ℕ → ℝ}
    (h : LevelEstimates W f μ e) (hb : 2 < base k) (s R : Fin d → ℝ) (H : ℝ)
    (hH : |H| ≤ l1 s)
    (hprefix : ∀ n (w : Word d k (n + 1)), W (n + 1) w → W n (prefixWord w))
    (hcube : ∀ n (w : Word d k n), W n w → ∃ p, InCube w p ∧ dot s p ≤ H)
    (p : ℕ) (D Croot Clevel δ : ℝ) (hD : 2 * D ^ 2 < base k)
    (hroot : ∀ j, |R j - 2 * f 0 j| ≤ Croot * δ ^ 2)
    (hmass : |2 * (∑ w, μ 0 w) - 1| ≤ Croot * δ ^ 2)
    (herr : ∀ n, e n ≤ Clevel * ((n : ℝ) + 1) ^ p * D ^ (2 * n + 2) * δ ^ 2) :
    dot s R ≤ H + supportConstant k p D Croot Clevel * l1 s * δ ^ 2 := by
  let r : ℝ := 2 * D ^ 2 / base k
  let a : ℝ := Clevel * D ^ 2 * δ ^ 2
  let g (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ p * r ^ n
  let c (n : ℕ) : ℝ := (2 / base k) ^ n * e n
  have hr : 0 ≤ r := by dsimp [r]; have := base_pos k; positivity
  have hr' : r < 1 := (div_lt_iff₀ (base_pos k)).mpr (by simpa using hD)
  have hSum : Summable g := summable_poly_geometric p hr hr'
  have hMajor : Summable (fun n => a * g n) := hSum.mul_left _
  have hc (n : ℕ) : 0 ≤ c n := by
    dsimp [c]
    have := h.error_nonneg n
    have := base_pos k
    positivity
  have hBound (n : ℕ) : c n ≤ a * g n := by
    have hb' : (0 : ℝ) ≤ 2 / base k := by have := base_pos k; positivity
    have hprod := mul_le_mul_of_nonneg_left (herr n) (pow_nonneg hb' n)
    refine hprod.trans_eq ?_
    dsimp [a, g, r]
    rw [pow_add D, pow_mul D 2 n, show 2 * D ^ 2 / base k = (2 / base k) * D ^ 2 by ring, mul_pow]
    ring
  have hSC := Summable.of_nonneg_of_le hc hBound hMajor
  have hTS := hSC.tsum_le_tsum hBound hMajor
  rw [tsum_mul_left] at hTS
  have hL := l1_nonneg s
  have hout := support_bound_of_summable h hb s R H (Croot * δ ^ 2) hH hprefix hcube hroot hmass hSC
  change dot s R ≤ H + l1 s * (2 * (Croot * δ ^ 2) + 6 * ∑' n, c n) at hout
  calc
    _ ≤ _ := hout
    _ ≤ H + l1 s * (2 * (Croot * δ ^ 2) + 6 * (a * ∑' n, g n)) := by gcongr
    _ = _ := by unfold supportConstant; dsimp [a, g, r]; ring

end Networks.MatrixTruncate

#print axioms Networks.MatrixTruncate.LevelEstimates.potential_step
#print axioms Networks.MatrixTruncate.support_bound_of_summable
#print axioms Networks.MatrixTruncate.support_bound
