import Networks.MatrixClock
import Networks.Gram
import Mathlib.Tactic.Module

/-! Register and history estimates for a computation on one matrix clock cycle.
All Frobenius norms use the unnormalized convention. A common ambient
normalization rescales every estimate by the same positive factor. -/

noncomputable section

namespace Networks.MatrixMachine.Cycle

open Networks.MatrixClock
open Matrix
open scoped Matrix.Norms.Frobenius

/-- The factor `2` is allowed on the first `n` ticks. Subsequent ticks are
nonexpansive. Each additive defect is multiplied at most `2^n` times. -/
theorem register_error {d : ℕ → ℝ} {e : ℝ} (n T : ℕ)
    (he : 0 ≤ e) (h0 : d 0 ≤ e)
    (hstep : ∀ t < T, d (t + 1) ≤ (if t < n then 2 else 1) * d t + e) :
    ∀ t ≤ T, d t ≤ 2 ^ min t n * ((t : ℝ) + 1) * e := by
  intro t ht
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have ht' : t < T := by omega
    have h := hstep t ht'
    have hd := ih (by omega)
    by_cases hn : t < n
    · simp only [ite_eq_left hn] at h
      rw [min_eq_left (show t + 1 ≤ n by omega), Nat.cast_succ, pow_succ]
      rw [min_eq_left (show t ≤ n by omega)] at hd
      have hp : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
      have hm := mul_nonneg (sub_nonneg.mpr hp) he
      nlinarith only [h, hd, hm, he]
    · have hnt : n ≤ t := by omega
      simp only [ite_eq_right hn, one_mul] at h
      rw [min_eq_right (show n ≤ t + 1 by omega), Nat.cast_succ]
      rw [min_eq_right hnt] at hd
      have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hm := mul_nonneg (sub_nonneg.mpr hp) he
      nlinarith only [h, hd, hm, he]

/-- The clock-length assumption gives a quadratic bound on every tick of
all the scalar registers, including the register that counts the levels. -/
theorem register_error_clock {d : ℕ → ℝ} {e : ℝ} (n T : ℕ)
    (hT : (2 : ℝ) ^ n ≤ T) (he : 0 ≤ e) (h0 : d 0 ≤ e)
    (hstep : ∀ t < T, d (t + 1) ≤ (if t < n then 2 else 1) * d t + e) :
    ∀ t ≤ T, d t ≤ (T : ℝ) * ((T : ℝ) + 1) * e := by
  intro t ht
  apply (register_error n T he h0 hstep t ht).trans
  have hp : (2 : ℝ) ^ min t n ≤ T :=
    (pow_le_pow_right₀ (by norm_num) (Nat.min_le_right t n)).trans hT
  refine mul_le_mul_of_nonneg_right ?_ he
  exact mul_le_mul hp (by exact_mod_cast Nat.add_le_add_right ht 1) (by positivity) (by positivity)

variable {N : ℕ}

/-- A localized update controls the new register on the retained history
`S * ξ`. Commuting the old register through `S` costs one additional defect.
No bound on the discarded history enters this estimate. -/
theorem affine_on_history {C C' S ξ : Mat N} {v v' b c u k : ℝ}
    (hv : v' = c * v + b) (hS : Contraction S) (hξ : Contraction ξ)
    (hup : ‖(C' - c • C - b • (1 : Mat N)) * S‖ ≤ u)
    (hcomm : ‖C * S - S * C‖ ≤ k) :
    ‖(C' - v' • (1 : Mat N)) * (S * ξ)‖ ≤
      |c| * ‖(C - v • (1 : Mat N)) * ξ‖ + u + |c| * k := by
  let E := C' - c • C - b • (1 : Mat N)
  have heq : (C' - v' • (1 : Mat N)) * (S * ξ) = (E * S) * ξ +
      c • (S * ((C - v • (1 : Mat N)) * ξ)) + c • ((C * S - S * C) * ξ) := by
    rw [hv]
    simp only [E, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      Matrix.mul_assoc, add_smul, smul_sub, smul_smul]
    module
  rw [heq]
  have hu : ‖(E * S) * ξ‖ ≤ u := (mul_right_le hξ _).trans hup
  have hk : ‖(C * S - S * C) * ξ‖ ≤ k := (mul_right_le hξ _).trans hcomm
  have hs := mul_left_le hS ((C - v • (1 : Mat N)) * ξ)
  calc
    _ ≤ ‖(E * S) * ξ‖ + ‖c • (S * ((C - v • (1 : Mat N)) * ξ))‖ +
        ‖c • ((C * S - S * C) * ξ)‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ u + |c| * ‖(C - v • (1 : Mat N)) * ξ‖ + |c| * k := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left hs (abs_nonneg c)))
        (mul_le_mul_of_nonneg_left hk (abs_nonneg c))
    _ = _ := by ring

/-- The positive-register branch test. The gap `v` converts a localized
register error to the mass of the zero branch selected in error. -/
theorem positive_test {C P ξ : Mat N} {v a b : ℝ}
    (hv : 0 ≤ v) (hP : Contraction P) (hξ : Contraction ξ)
    (hzero : ‖C * P‖ ≤ a) (hcomm : ‖C * P - P * C‖ ≤ b) :
    v * ‖P * ξ‖ ≤ ‖(C - v • (1 : Mat N)) * ξ‖ + a + b := by
  have heq : v • (P * ξ) = (C * P) * ξ - (C * P - P * C) * ξ -
      P * ((C - v • (1 : Mat N)) * ξ) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, Matrix.mul_assoc]
    module
  rw [show v * ‖P * ξ‖ = ‖v • (P * ξ)‖ by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv], heq]
  have hz := (mul_right_le hξ (C * P)).trans hzero
  have hc := (mul_right_le hξ (C * P - P * C)).trans hcomm
  have hd := mul_left_le hP ((C - v • (1 : Mat N)) * ξ)
  have hs := (norm_sub_le ((C * P) * ξ - (C * P - P * C) * ξ)
      (P * ((C - v • (1 : Mat N)) * ξ))).trans
    (add_le_add (norm_sub_le ((C * P) * ξ) ((C * P - P * C) * ξ)) le_rfl)
  linarith

/-- A clock flag marks a known scalar value `w`. The absolute distance
from the intended clock value controls the norm on the flagged history. -/
theorem clock_test {C H ξ : Mat N} {v w e k : ℝ}
    (hH : Contraction H) (hξ : Contraction ξ)
    (hflag : ‖(C - w • (1 : Mat N)) * H‖ ≤ e)
    (hcomm : ‖C * H - H * C‖ ≤ k) :
    |v - w| * ‖H * ξ‖ ≤ ‖(C - v • (1 : Mat N)) * ξ‖ + e + k := by
  have heq : (v - w) • (H * ξ) = ((C - w • (1 : Mat N)) * H) * ξ -
      (C * H - H * C) * ξ - H * ((C - v • (1 : Mat N)) * ξ) := by
    simp only [sub_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, Matrix.mul_assoc]
    module
  rw [← Real.norm_eq_abs, ← norm_smul, heq]
  have he := (mul_right_le hξ ((C - w • (1 : Mat N)) * H)).trans hflag
  have hk := (mul_right_le hξ (C * H - H * C)).trans hcomm
  have hd := mul_left_le hH ((C - v • (1 : Mat N)) * ξ)
  have hs := (norm_sub_le (((C - w • (1 : Mat N)) * H) * ξ - (C * H - H * C) * ξ)
      (H * ((C - v • (1 : Mat N)) * ξ))).trans
    (add_le_add (norm_sub_le (((C - w • (1 : Mat N)) * H) * ξ) ((C * H - H * C) * ξ)) le_rfl)
  linarith

/-- A positive semidefinite slack variable cannot cancel a positive
scalar times the identity in the Frobenius norm. -/
theorem positive_slack_lower {B : Mat N} (hB : B.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (X : Mat N) : a * ‖X‖ ≤ ‖(a • (1 : Mat N) + B) * X‖ := by
  let D := a • (1 : Mat N) + B
  have hstar : Bᴴ = B := hB.isHermitian
  have heq : Dᴴ * D - (a * a) • (1 : Mat N) = Bᴴ * B + (2 * a) • B := by
    simp only [D, conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_one, hstar,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hp : (Dᴴ * D - (a * a) • (1 : Mat N)).PosSemidef := by
    rw [heq]
    exact (posSemidef_conjTranspose_mul_self B).add (hB.smul (by positivity : 0 ≤ 2 * a))
  have ht := (hp.conjTranspose_mul_mul_same X).trace_nonneg
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc] at ht
  apply (sq_le_sq₀ (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _)).mp
  change (a * ‖X‖) ^ 2 ≤ ‖D * X‖ ^ 2
  simp only [mul_pow, Networks.Gram.frobenius_sq_eq_trace, conjTranspose_mul, Matrix.mul_assoc]
  rw [pow_two a]
  linarith

/-- The zero-register branch test. `Q` is the complementary projection
and `B` is the positive semidefinite slack in the flag equation. -/
theorem zero_test {C Q B ξ : Mat N} {a e k : ℝ} (ha : 0 ≤ a) (hB : B.PosSemidef)
    (hQ : Contraction Q) (hξ : Contraction ξ)
    (hflag : ‖(C - a • (1 : Mat N) - B) * Q‖ ≤ e)
    (hcomm : ‖C * Q - Q * C‖ ≤ k) : a * ‖Q * ξ‖ ≤ ‖C * ξ‖ + e + k := by
  let F := (C - a • (1 : Mat N) - B) * Q
  have heq : (a • (1 : Mat N) + B) * (Q * ξ) = Q * (C * ξ) +
      (C * Q - Q * C) * ξ - F * ξ := by
    simp only [F, add_mul, sub_mul, smul_mul_assoc, one_mul, Matrix.mul_assoc]
    abel
  apply (positive_slack_lower hB ha (Q * ξ)).trans
  rw [heq]
  have hs := (norm_sub_le (Q * (C * ξ) + (C * Q - Q * C) * ξ) (F * ξ)).trans
    (add_le_add (norm_add_le (Q * (C * ξ)) ((C * Q - Q * C) * ξ)) le_rfl)
  have h₁ := mul_left_le hQ (C * ξ)
  have h₂ := (mul_right_le hξ (C * Q - Q * C)).trans hcomm
  have h₃ := (mul_right_le hξ F).trans hflag
  linarith

/-- Errors from three branch factors add without a stability multiplier. -/
theorem discard_three {A B C ξ : Mat N} (hA : Contraction A) (hB : Contraction B) :
    ‖(A * B * C) * ξ - ξ‖ ≤ ‖A * ξ - ξ‖ + ‖B * ξ - ξ‖ + ‖C * ξ - ξ‖ := by
  have heq : (A * B * C) * ξ - ξ = A * (B * (C * ξ - ξ)) +
      A * (B * ξ - ξ) + (A * ξ - ξ) := by
    simp only [Matrix.mul_assoc, mul_sub]
    abel
  rw [heq]
  have h := (norm_add_le (A * (B * (C * ξ - ξ)) + A * (B * ξ - ξ)) (A * ξ - ξ)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have h₁ := (mul_left_le hA (B * (C * ξ - ξ))).trans (mul_left_le hB _)
  have h₂ := mul_left_le hA (B * ξ - ξ)
  linarith

/-- One-sided localized output error may be tested on the initial history
at the cost of the operator bound times the accumulated discarded mass. -/
theorem replace_history {F S ξ H : Mat N} {e M d : ℝ}
    (hξ : Contraction ξ) (h : ‖F * S‖ ≤ e) (hF : opNorm F ≤ M)
    (hd : ‖S * ξ - H‖ ≤ d) (hM : 0 ≤ M) : ‖F * H‖ ≤ e + M * d := by
  have heq : F * H = (F * S) * ξ - F * (S * ξ - H) := by
    rw [mul_sub, Matrix.mul_assoc]
    abel
  calc
    ‖F * H‖ ≤ ‖(F * S) * ξ‖ + ‖F * (S * ξ - H)‖ := heq ▸ norm_sub_le _ _
    _ ≤ e + M * d := add_le_add ((mul_right_le hξ _).trans h)
      ((frobenius_mul_left _ _).trans (mul_le_mul hF hd (norm_nonneg _) hM))

/-- Add one bound for each discarded factor product along the cycle. -/
theorem history_error (ξ : ℕ → Mat N) {T : ℕ} {e : ℝ}
    (hstep : ∀ t < T, ‖ξ (t + 1) - ξ t‖ ≤ e) :
    ∀ t ≤ T, ‖ξ t - ξ 0‖ ≤ (t : ℝ) * e := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (norm_sub_le (ξ (t + 1) - ξ t) (ξ 0 - ξ t)).trans
      (add_le_add (hstep t (by omega)) (by simpa only [norm_sub_rev] using ih (by omega)))
    rw [show (ξ (t + 1) - ξ t) - (ξ 0 - ξ t) = ξ (t + 1) - ξ 0 by abel] at h
    simpa [Nat.cast_succ, add_mul, one_mul, add_comm] using h

/-- If each word update incurs `ε`, then each sum update incurs `ε`
plus the current word error divided by `T`. Reading a row uses two linear
budgets in this normalized scale. -/
theorem output_error {z y : ℕ → ℝ} {T : ℕ} {ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) (hz0 : z 0 ≤ ε) (hy0 : y 0 ≤ ε)
    (hz : ∀ t < T, z (t + 1) ≤ z t + ε)
    (hy : ∀ t < T, y (t + 1) ≤ y t + ε + z t / T) :
    ∀ t ≤ T, z t ≤ ((t : ℝ) + 1) * ε ∧ y t ≤ (2 * (t : ℝ) + 1) * ε := by
  intro t ht
  induction t with
  | zero => simpa using And.intro hz0 hy0
  | succ t ih =>
    have ht' : t < T := by omega
    obtain ⟨hzt, hyt⟩ := ih (by omega)
    have hz' := hz t ht'
    have hy' := hy t ht'
    have hrT : (0 : ℝ) < T := by exact_mod_cast hT
    have hb : (t : ℝ) + 1 ≤ T := by exact_mod_cast (show t + 1 ≤ T by omega)
    have hterm : z t / (T : ℝ) ≤ ε := (div_le_iff₀ hrT).2 <|
      hzt.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hb hε)
    rw [Nat.cast_succ]
    constructor <;> nlinarith only [hzt, hyt, hz', hy', hterm]

end Networks.MatrixMachine.Cycle

#print axioms Networks.MatrixMachine.Cycle.affine_on_history
#print axioms Networks.MatrixMachine.Cycle.positive_test
#print axioms Networks.MatrixMachine.Cycle.zero_test
#print axioms Networks.MatrixMachine.Cycle.clock_test
#print axioms Networks.MatrixMachine.Cycle.register_error_clock
#print axioms Networks.MatrixMachine.Cycle.history_error
#print axioms Networks.MatrixMachine.Cycle.output_error
