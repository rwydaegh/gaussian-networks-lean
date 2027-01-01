import Networks.HeatPosteriorTilt

/-! Conditional resampling for the bounded matrix term in the heat replacement lemma. -/

noncomputable section

open scoped BigOperators Classical
open Finset
open Networks.Posterior Networks.LupinPosterior Networks.HeatPosterior

namespace Networks.Heat.Resample

variable {A J : Type*} [Fintype A] [Fintype J]

/-- The probability weight of a tuple drawn independently from the law `q`. -/
def iidWeight {m : ℕ} (q : A → ℝ) (x : Fin m → A) : ℝ :=
  ∏ i, q (x i)

/-- Normalized one-draw weights give normalized iid tuple weights. -/
theorem iidWeight_sum {m : ℕ} (q : A → ℝ) (hq : ∑ a, q a = 1) :
    ∑ x : Fin m → A, iidWeight q x = 1 := by
  simp only [iidWeight, ← Fintype.prod_sum, hq, Finset.prod_const_one]

/-- The empirical mean of one real-valued component. -/
def average {m : ℕ} (f : A → ℝ) (x : Fin m → A) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, f (x i)

private theorem weight_prod {m : ℕ} (q : A → ℝ) (g : Fin m → A → ℝ) :
    binaryAverage (iidWeight q) (fun x => ∏ i, g i (x i)) =
      ∏ i, binaryAverage q (g i) := by
  simp only [binaryAverage, iidWeight, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

private theorem prod_single_factor {m : ℕ} (i : Fin m) (b : ℝ) :
    (∏ k : Fin m, if k = i then b else 1) = b := by
  rw [Finset.prod_eq_single_of_mem i (mem_univ i) (fun k _ hk => ite_eq_right hk), ite_eq_left rfl]

/-- A one-coordinate test against an independent tuple has the original expectation. -/
theorem coordinate_mean {m : ℕ} (q f : A → ℝ) (hq : ∑ a, q a = 1) (i : Fin m) :
    binaryAverage (iidWeight q) (fun x => f (x i)) = binaryAverage q f := by
  let g : Fin m → A → ℝ := fun k a => if k = i then f a else 1
  have hx (x : Fin m → A) : (∏ k, g k (x k)) = f (x i) := by
    rw [Finset.prod_eq_single_of_mem i (mem_univ i)]
    · simp [g]
    · intro k _ hk
      simp [g, hk]
  have hg (k : Fin m) : binaryAverage q (g k) = if k = i then binaryAverage q f else 1 := by
    by_cases hk : k = i
    · simp [g, hk]
    · simp [g, hk, binaryAverage, hq]
  simpa only [hx, hg, prod_single_factor] using weight_prod q g

private theorem coordinate_cross {m : ℕ} (q f : A → ℝ) (hq : ∑ a, q a = 1)
    (i j : Fin m) (hij : i ≠ j) :
    binaryAverage (iidWeight q) (fun x => f (x i) * f (x j)) = binaryAverage q f ^ 2 := by
  let g : Fin m → A → ℝ := fun k a => if k = i then f a else 1
  let h : Fin m → A → ℝ := fun k a => if k = j then f a else 1
  have hsingle (l : Fin m) (x : Fin m → A) : (∏ k, if k = l then f (x k) else 1) =
      f (x l) := by
    rw [Finset.prod_eq_single_of_mem l (mem_univ l) (fun k _ hk => ite_eq_right hk), ite_eq_left rfl]
  have hx (x : Fin m → A) : (∏ k, g k (x k) * h k (x k)) = f (x i) * f (x j) := by
    rw [Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) (hsingle i x) (hsingle j x)
  have hg (k : Fin m) : binaryAverage q (fun a => g k a * h k a) =
      (if k = i then binaryAverage q f else 1) * (if k = j then binaryAverage q f else 1) := by
    by_cases hi : k = i
    · simp [g, h, hi, hij]
    · by_cases hj : k = j
      · simp [g, h, hj, Ne.symm hij]
      · simp [g, h, hi, hj, binaryAverage, hq]
  have hw := weight_prod q (fun k a => g k a * h k a)
  simp only [hx, hg, Finset.prod_mul_distrib, prod_single_factor, ← sq] at hw
  exact hw

private theorem mean_sum {O I : Type*} [Fintype O] [Fintype I] (p : O → ℝ)
    (f : I → O → ℝ) :
    binaryAverage p (fun x => ∑ i, f i x) = ∑ i, binaryAverage p (f i) := by
  simp only [binaryAverage, Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_smul {O : Type*} [Fintype O] (p : O → ℝ) (c : ℝ) (f : O → ℝ) :
    binaryAverage p (fun x => c * f x) = c * binaryAverage p f := by
  simp only [binaryAverage, Finset.mul_sum, mul_left_comm _ c]

/-- The average of the resampled components has the original conditional mean. -/
theorem average_mean {m : ℕ} (hm : 0 < m) (q f : A → ℝ) (hq : ∑ a, q a = 1) :
    binaryAverage (iidWeight (m := m) q) (average f) = binaryAverage q f := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change binaryAverage (iidWeight q) (fun x : Fin m → A =>
    (m : ℝ)⁻¹ * ∑ i, f (x i)) = _
  rw [mean_smul, mean_sum]
  simp [coordinate_mean q f hq, nsmul_eq_mul, hm']

/-- The conditional second moment contains one diagonal term per draw and one
product of conditional means for each ordered pair of distinct draws. -/
theorem average_sq {m : ℕ} (hm : 0 < m) (q f : A → ℝ) (hq : ∑ a, q a = 1) :
    binaryAverage (iidWeight (m := m) q) (fun x => average f x ^ 2) =
      (m : ℝ)⁻¹ * binaryAverage q (fun a => f a ^ 2) +
        (1 - (m : ℝ)⁻¹) * binaryAverage q f ^ 2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let μ := binaryAverage q f
  let v := binaryAverage q (fun a => f a ^ 2)
  have hpair (i j : Fin m) :
      binaryAverage (iidWeight q) (fun x => f (x i) * f (x j)) =
        (if i = j then v - μ ^ 2 else 0) + μ ^ 2 := by
    by_cases hij : i = j
    · subst j
      simpa only [ite_true, sub_add_cancel, ← sq, v] using
        coordinate_mean q (fun a => f a ^ 2) hq i
    · simpa only [ite_eq_right hij, zero_add, μ] using coordinate_cross q f hq i j hij
  have hdouble (x : Fin m → A) : average f x ^ 2 =
      ((m : ℝ)⁻¹) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, f (x i) * f (x j) := by
    rw [average, mul_pow, pow_two (∑ i : Fin m, f (x i)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp only [hdouble, mean_smul, mean_sum]
  change ((m : ℝ)⁻¹) ^ 2 * (∑ i : Fin m, ∑ j : Fin m,
    binaryAverage (iidWeight q) (fun x => f (x i) * f (x j))) = _
  have hdiag (i : Fin m) : (∑ j : Fin m, if i = j then v - μ ^ 2 else 0) = v - μ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [hpair, Finset.sum_add_distrib, hdiag, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (v - μ ^ 2) + (m : ℝ) * ((m : ℝ) * μ ^ 2)) =
    (m : ℝ)⁻¹ * v + (1 - (m : ℝ)⁻¹) * μ ^ 2
  field_simp [hm']
  ring

/-- Average a test function over the conditioning law and its conditional iid draws. -/
def iidAverage {m : ℕ} (pJ : J → ℝ) (q : J → A → ℝ) (f : J → (Fin m → A) → ℝ) : ℝ :=
  binaryAverage pJ (fun z => binaryAverage (iidWeight (q z)) (f z))

/-- The diagonal and off-diagonal second moments after averaging over the conditioning law. -/
theorem iidAverage_sq {m : ℕ} (hm : 0 < m) (pJ : J → ℝ) (q : J → A → ℝ)
    (hq : ∀ z, pJ z ≠ 0 → ∑ a, q z a = 1) (f : A → ℝ) :
    iidAverage pJ q (fun _ (x : Fin m → A) => average f x ^ 2) =
      (m : ℝ)⁻¹ * binaryAverage pJ (fun z => binaryAverage (q z) (fun a => f a ^ 2)) +
        (1 - (m : ℝ)⁻¹) * binaryAverage pJ (fun z => binaryAverage (q z) f ^ 2) := by
  unfold iidAverage binaryAverage
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : pJ z = 0
  · simp [hz]
  · have h := average_sq hm (q z) f (hq z hz)
    unfold binaryAverage at h
    dsimp only at h ⊢
    rw [h]
    ring

/-- Conditional copies reduce the variance part by `m⁻¹` and preserve the conditional mean.
If the latter satisfies the centered contraction estimate, this gives the replacement bound. -/
theorem iidAverage_sq_le {m : ℕ} (hm : 0 < m) (pJ : J → ℝ) (q : J → A → ℝ)
    (hpJ : ∀ z, 0 ≤ pJ z) (hq : ∀ z, pJ z ≠ 0 → ∑ a, q z a = 1) (f : A → ℝ) (σ : ℝ)
    (hc : binaryAverage pJ (fun z => binaryAverage (q z) f ^ 2) ≤
      σ ^ 2 * binaryAverage pJ (fun z => binaryAverage (q z) (fun a => f a ^ 2))) :
    iidAverage pJ q (fun _ (x : Fin m → A) => average f x ^ 2) ≤
      ((m : ℝ)⁻¹ + σ ^ 2) * binaryAverage pJ (fun z => binaryAverage (q z) (fun a => f a ^ 2)) := by
  let d := binaryAverage pJ (fun z => binaryAverage (q z) (fun a => f a ^ 2))
  let c := binaryAverage pJ (fun z => binaryAverage (q z) f ^ 2)
  have hcn : 0 ≤ c := Finset.sum_nonneg fun z _ => mul_nonneg (hpJ z) (sq_nonneg _)
  rw [iidAverage_sq hm pJ q hq f]
  change (m : ℝ)⁻¹ * d + (1 - (m : ℝ)⁻¹) * c ≤ ((m : ℝ)⁻¹ + σ ^ 2) * d
  change c ≤ σ ^ 2 * d at hc
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith only [hc, mul_nonneg (inv_nonneg.mpr hm') hcn]

/-- A test coefficient fixed by the conditioning variable sees the same conditional
matrix mean after resampling. -/
theorem iidAverage_mul {m : ℕ} (hm : 0 < m) (pJ : J → ℝ) (q : J → A → ℝ)
    (hq : ∀ z, pJ z ≠ 0 → ∑ a, q z a = 1) (f : A → ℝ) (b : J → ℝ) :
    iidAverage pJ q (fun z (x : Fin m → A) => b z * average f x) =
      binaryAverage pJ (fun z => b z * binaryAverage (q z) f) := by
  unfold iidAverage
  simp only [mean_smul]
  unfold binaryAverage
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : pJ z = 0
  · simp [hz]
  · have h := average_mean hm (q z) f (hq z hz)
    unfold binaryAverage at h
    dsimp only at h ⊢
    rw [h]

section WordLaw

variable {Ω : Type*} [Fintype Ω]

omit [Fintype J] in
private theorem joint_mass (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) (z : J) :
    binaryRightMarginal (joint p observe rest) z = marginal rest p z := by
  unfold binaryRightMarginal joint marginal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hz : rest ω = z <;> simp [hz]

/-- The conditional law of the observed word. A zero-mass fibre does not
contribute to the joint draw law. -/
def conditionalWeights (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) (z : J) (a : A) : ℝ :=
  joint p observe rest a z / marginal rest p z

omit [Fintype J] in
theorem conditionalWeights_sum (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) (z : J)
    (hz : marginal rest p z ≠ 0) : ∑ a, conditionalWeights p observe rest z a = 1 := by
  simp only [conditionalWeights, ← Finset.sum_div]
  rw [← binaryRightMarginal, joint_mass, div_self hz]

omit [Fintype J] in
private theorem mean_conditionalWeights (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (f : A → ℝ) (z : J) :
    binaryAverage (conditionalWeights p observe rest z) f =
      binaryConditionalMean (joint p observe rest) f z := by
  simp only [binaryAverage, conditionalWeights, binaryConditionalMean, div_mul_eq_mul_div,
    ← Finset.sum_div, joint_mass]

/-- Combining the conditional weights with the conditioning law gives back the
original joint law of the two observations. -/
theorem mean_conditional (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J)
    (f : A → J → ℝ) :
    binaryAverage (marginal rest p) (fun z =>
      binaryAverage (conditionalWeights p observe rest z) (fun a => f a z)) =
    binaryAverage p (fun ω => f (observe ω) (rest ω)) := by
  have h := marginal_sum_mul p (fun ω => (observe ω, rest ω)) (fun s => f s.1 s.2)
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h
  unfold binaryAverage
  rw [← h]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Finset.mul_sum, conditionalWeights]
  apply Finset.sum_congr rfl
  intro a _
  change marginal rest p z * (joint p observe rest a z / marginal rest p z * f a z) =
    joint p observe rest a z * f a z
  by_cases hz : marginal rest p z = 0
  · have hJ : ∀ a, 0 ≤ joint p observe rest a z := fun a => marginal_nonneg hp _ _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hJ a).mp
      ((joint_mass p observe rest z).trans hz) a (mem_univ a)
    simp [hz, hzero]
  · field_simp [hz]

/-- Resampling preserves the expectation against any test fixed by the conditioning words.
For the replacement coupling the test coefficient is the conditional expectation of an entry
of `δ Gᵀ`, whose conditional independence from the observed word allows this test. -/
theorem conditional_iidAverage_mul {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (f : A → ℝ) (b : J → ℝ) :
    iidAverage (marginal rest p) (conditionalWeights p observe rest)
      (fun z (x : Fin m → A) => b z * average f x) =
      binaryAverage p (fun ω => b (rest ω) * f (observe ω)) := by
  rw [iidAverage_mul hm _ _ (conditionalWeights_sum p observe rest)]
  simp_rw [← mean_smul]
  exact mean_conditional p hp observe rest (fun a z => b z * f a)

/-- The resampled mean of one centered component satisfies the bound in the heat
replacement lemma, with the contraction taken from the finite posterior. -/
theorem conditional_iidAverage_sq_le {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (σ : ℝ)
    (hc : SmallCorrelation σ p observe rest) (f : A → ℝ)
    (hcenter : binaryAverage p (fun ω => f (observe ω)) = 0) :
    iidAverage (marginal rest p) (conditionalWeights p observe rest)
      (fun _ (x : Fin m → A) => average f x ^ 2) ≤
        ((m : ℝ)⁻¹ + σ ^ 2) * binaryAverage p (fun ω => f (observe ω) ^ 2) := by
  have hcenter' : binaryAverage (marginal observe p) f = 0 := by
    rw [binaryAverage, marginal_sum_mul]
    exact hcenter
  have hcontract := hc f hcenter'
  have he := mean_conditional p hp observe rest (fun a _ => f a ^ 2)
  rw [← he]
  apply iidAverage_sq_le hm _ _ (marginal_nonneg hp rest) (conditionalWeights_sum p observe rest)
  rw [he]
  simp only [mean_conditionalWeights]
  simpa only [binaryAverage, marginal_sum_mul p observe (fun a => f a ^ 2)] using hcontract

end WordLaw

variable {r c : Type*} [Fintype r] [Fintype c]

/-- The squared Frobenius norm is the sum of the squares of the entries. -/
def frobeniusSq (M : Matrix r c ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

theorem frobeniusSq_eq_trace (M : Matrix r c ℝ) :
    frobeniusSq M = Matrix.trace (M.transpose * M) := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    pow_two]
  exact Finset.sum_comm

/-- Entrywise empirical mean of the resampled matrices. -/
def averageMatrix {m : ℕ} (M : A → Matrix r c ℝ) (x : Fin m → A) : Matrix r c ℝ :=
  fun i j => average (fun a => M a i j) x

/-- Conditional copies of a centered matrix have expected squared Frobenius norm
at most `(m⁻¹ + σ²)` times that of the original matrix. -/
theorem conditional_iidAverage_frobeniusSq_le {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (σ : ℝ)
    (hc : SmallCorrelation σ p observe rest) (M : A → Matrix r c ℝ)
    (hcenter : ∀ i j, binaryAverage p (fun ω => M (observe ω) i j) = 0) :
    iidAverage (marginal rest p) (conditionalWeights p observe rest)
      (fun _ (x : Fin m → A) => frobeniusSq (averageMatrix M x)) ≤
        ((m : ℝ)⁻¹ + σ ^ 2) * binaryAverage p (fun ω => frobeniusSq (M (observe ω))) := by
  simp only [iidAverage, frobeniusSq, mean_sum, averageMatrix, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    conditional_iidAverage_sq_le hm p hp observe rest σ hc (fun a => M a i j) (hcenter i j)

/-- Resampling preserves the expected matrix pairing against a test fixed by the
conditioning words. -/
theorem conditional_iidAverage_matrix_pair {Ω : Type*} [Fintype Ω] {m : ℕ} (hm : 0 < m)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J)
    (M : A → Matrix r c ℝ) (B : J → Matrix r c ℝ) :
    iidAverage (marginal rest p) (conditionalWeights p observe rest)
      (fun z (x : Fin m → A) => ∑ i, ∑ j, B z i j * averageMatrix M x i j) =
        binaryAverage p (fun ω => ∑ i, ∑ j, B (rest ω) i j * M (observe ω) i j) := by
  simp only [iidAverage, mean_sum, averageMatrix]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    conditional_iidAverage_mul hm p hp observe rest (fun a => M a i j) (fun z => B z i j)

end Networks.Heat.Resample
