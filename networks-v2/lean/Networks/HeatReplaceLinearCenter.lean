import Networks.HeatReplaceLinearSpectral

/-! Weighted finite expectations for the spectral split in the replacement proof. -/

noncomputable section

namespace Networks.HeatReplace

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]
variable {p : Ω → ℝ}

private theorem weighted_square_sub (x : Ω → ℝ) (hp : ∑ a, p a = 1) :
    ∑ a, p a * (x a - ∑ b, p b * x b) ^ 2 =
      (∑ a, p a * (x a) ^ 2) - (∑ b, p b * x b) ^ 2 := by
  let m := ∑ b, p b * x b
  change ∑ a, p a * (x a - m) ^ 2 = (∑ a, p a * (x a) ^ 2) - m ^ 2
  calc
    _ = ∑ a, (p a * (x a) ^ 2 - (p a * x a) * (2 * m) + p a * m ^ 2) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp]
      change (∑ a, p a * (x a) ^ 2) - m * (2 * m) + 1 * m ^ 2 = _
      ring

/-- The expected squared Frobenius norm after centering is the second moment
minus the squared norm of the mean. -/
theorem weighted_froSq_sub_mean (p : Ω → ℝ) (hp : ∑ a, p a = 1)
    (M : Ω → Matrix ι ι ℝ) :
    (∑ a, p a * froSq (M a - ∑ b, p b • M b)) =
      (∑ a, p a * froSq (M a)) - froSq (∑ a, p a • M a) := by
  simp only [froSq_eq_sum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  have swap (f : Ω → ι → ι → ℝ) :
      (∑ a, ∑ i, ∑ j, f a i j) = ∑ i, ∑ j, ∑ a, f a i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [swap (fun a i j => p a * (M a i j - ∑ b, p b * M b i j) ^ 2),
    swap (fun a i j => p a * (M a i j) ^ 2)]
  simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    weighted_square_sub (p := p) (fun a => M a i j) hp

variable [DecidableEq ι] {M : Ω → Matrix ι ι ℝ} {h : ℝ}

/-- The low matrix with its weighted mean subtracted. -/
def centeredLow (p : Ω → ℝ) (h : ℝ) (hM : ∀ a, (M a).IsHermitian) (a : Ω) : Matrix ι ι ℝ :=
  lowPart h (hM a) - ∑ b, p b • lowPart h (hM b)

/-- For a centered input matrix this is the paper's `M - M_h + E M_h`. -/
theorem centeredLow_eq_add_mean_high (hM : ∀ a, (M a).IsHermitian)
    (hmean : ∑ a, p a • M a = 0) (a : Ω) :
    centeredLow p h hM a = M a - highPart h (hM a) + ∑ b, p b • highPart h (hM b) := by
  simp only [centeredLow, lowPart_eq_sub, smul_sub, Finset.sum_sub_distrib, hmean, zero_sub,
    sub_neg_eq_add]

theorem weighted_centeredLow_eq_zero (hM : ∀ a, (M a).IsHermitian) (hp : ∑ a, p a = 1) :
    ∑ a, p a • centeredLow p h hM a = 0 := by
  simp only [centeredLow, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp,
    one_smul, sub_self]

/-- Centering the low part at most doubles the operator bound. -/
theorem norm_centeredLow_le (hM : ∀ a, (M a).IsHermitian)
    (hp₀ : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (hh : 0 ≤ h) (a : Ω) :
    ‖centeredLow p h hM a‖ ≤ 2 * h := by
  let L := fun a => lowPart h (hM a)
  have hmean : ‖∑ b, p b • L b‖ ≤ h := by
    calc
      _ ≤ ∑ b, ‖p b • L b‖ := norm_sum_le _ _
      _ ≤ ∑ b, p b * h := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_smul, Real.norm_of_nonneg (hp₀ b)]
        exact mul_le_mul_of_nonneg_left (norm_lowPart_le hh (hM b)) (hp₀ b)
      _ = h := by rw [← Finset.sum_mul, hp, one_mul]
  change ‖L a - ∑ b, p b • L b‖ ≤ _
  calc
    _ ≤ ‖L a‖ + ‖∑ b, p b • L b‖ := norm_sub_le _ _
    _ ≤ h + h := add_le_add (norm_lowPart_le hh (hM a)) hmean
    _ = _ := by ring

/-- Truncation and centering can each only decrease the Frobenius second moment. -/
theorem weighted_froSq_centeredLow_le (hM : ∀ a, (M a).IsHermitian)
    (hp₀ : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) :
    (∑ a, p a * froSq (centeredLow p h hM a)) ≤ ∑ a, p a * froSq (M a) := by
  change (∑ a, p a * froSq (lowPart h (hM a) - ∑ b, p b • lowPart h (hM b))) ≤ _
  rw [weighted_froSq_sub_mean p hp (fun a => lowPart h (hM a))]
  exact (sub_le_self _ (froSq_nonneg _)).trans <|
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (froSq_lowPart_le h (hM a)) (hp₀ a)

/-- Expected rank is controlled by the original Frobenius second moment. -/
theorem weighted_rank_highProjection_le (hM : ∀ a, (M a).IsHermitian)
    (hp₀ : ∀ a, 0 ≤ p a) (hh : 0 < h) :
    (∑ a, p a * ((highProjection h (hM a)).rank : ℝ)) ≤
      (∑ a, p a * froSq (M a)) / h ^ 2 := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun a _ => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rank_highProjection_le hh (hM a)) (hp₀ a)

/-- The paper's threshold `1 + √(j / F)` gives expected rank at most `2F`. -/
theorem weighted_rank_highProjection_le_budget (hM : ∀ a, (M a).IsHermitian)
    (hp₀ : ∀ a, 0 ≤ p a) {F j : ℝ} (hF : 0 < F) (hj : 0 ≤ j)
    (henergy : (∑ a, p a * froSq (M a)) ≤ 2 * j) :
    ∑ a, p a * ((highProjection (1 + Real.sqrt (j / F)) (hM a)).rank : ℝ) ≤ 2 * F := by
  let r := Real.sqrt (j / F)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hh : 0 < 1 + r := by linarith
  refine (weighted_rank_highProjection_le hM hp₀ hh).trans ?_
  rw [div_le_iff₀ (sq_pos_of_pos hh)]
  have hsq : r ^ 2 = j / F := Real.sq_sqrt (div_nonneg hj hF.le)
  have hrF : r ^ 2 * F = j := by rw [hsq, div_mul_cancel₀ _ hF.ne']
  have hmono : r ^ 2 ≤ (1 + r) ^ 2 := by
    apply pow_le_pow_left₀ hr
    linarith
  nlinarith only [henergy, hrF, mul_le_mul_of_nonneg_right hmono hF.le]

end Networks.HeatReplace
