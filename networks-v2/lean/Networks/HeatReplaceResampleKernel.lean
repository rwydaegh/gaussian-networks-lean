import Networks.HeatReplaceResample
import Networks.LupinMixture

/-! Attach the conditional iid copies to an arbitrary conditional noise law. -/

noncomputable section

open scoped BigOperators Classical
open MeasureTheory
open Networks.Posterior Networks.LupinPosterior Networks.HeatPosterior

namespace Networks.Heat.Resample

section FiniteKernel

variable {S T : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSpace T]

/-- Draw a finite label `s` and then draw the ambient noise from `ν s`. -/
def finiteKernelLaw (p : S → ℝ) (ν : S → Measure T) : Measure (S × T) :=
  LupinMixture.mix p (fun s => (ν s).map (Prod.mk s))

theorem probability_finiteKernelLaw (p : S → ℝ) (ν : S → Measure T)
    [∀ s, IsProbabilityMeasure (ν s)] (hp : p ∈ simplex S) :
    IsProbabilityMeasure (finiteKernelLaw p ν) := by
  have : ∀ s, IsProbabilityMeasure ((ν s).map (Prod.mk s)) := fun s => by
    constructor
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
    simp
  exact LupinMixture.probability_mix _ _ hp.1 hp.2

/-- Integrating in the joint law averages the conditional integrals with the finite weights. -/
theorem integral_finiteKernelLaw (p : S → ℝ) (ν : S → Measure T) (hp : ∀ s, 0 ≤ p s)
    (f : S × T → ℝ) (hf : Measurable f)
    (hi : ∀ s, Integrable (fun y => f (s, y)) (ν s)) :
    (∫ x, f x ∂finiteKernelLaw p ν) = binaryAverage p (fun s => ∫ y, f (s, y) ∂ν s) := by
  have hm (s : S) : Integrable f ((ν s).map (Prod.mk s)) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_prodMk_left.aemeasurable).mpr (hi s)
  rw [finiteKernelLaw, LupinMixture.integral_mix _ _ hp hm]
  simp only [binaryAverage, integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable]

private theorem map_finiteKernelLaw_label {J : Type*} [MeasurableSpace J]
    (p : S → ℝ) (ν : S → Measure T) (g : S → J) (hg : Measurable g) :
    (finiteKernelLaw p ν).map (fun y => (g y.1, y.2)) =
      LupinMixture.mix p (fun s => (ν s).map (Prod.mk (g s))) := by
  have hm : Measurable (fun y : S × T => (g y.1, y.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  ext U hU
  rw [Measure.map_apply hm hU, finiteKernelLaw, LupinMixture.mix_apply, LupinMixture.mix_apply]
  simp_rw [Measure.map_apply measurable_prodMk_left (hm hU),
    Measure.map_apply measurable_prodMk_left hU]
  rfl

end FiniteKernel

section CopyLaw

variable {Ω A J T : Type*} [Fintype Ω] [Fintype A] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J] [MeasurableSpace T]

/-- The probability experiment on the original words and the ambient noise,
with the conditional noise law depending on `rest` alone. -/
def wordNoiseLaw (p : Ω → ℝ) (rest : Ω → J) (ν : J → Measure T) : Measure (Ω × T) :=
  finiteKernelLaw p (ν ∘ rest)

/-- Joint finite weights of the conditioning words and the iid draws. -/
def copyWeights (m : ℕ) (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) :
    J × (Fin m → A) → ℝ :=
  fun s => marginal rest p s.1 * iidWeight (conditionalWeights p observe rest s.1) s.2

/-- Given the conditioning words, the resampled words are iid and the ambient
noise draw has law `ν` independently of the resampled words. -/
def copyNoiseLaw (m : ℕ) (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (ν : J → Measure T) : Measure ((J × (Fin m → A)) × T) :=
  finiteKernelLaw (copyWeights m p observe rest) (fun s => ν s.1)

omit [Fintype A] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J] in
private theorem copyWeights_nonneg {m : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) (rest : Ω → J) (s : J × (Fin m → A)) :
    0 ≤ copyWeights m p observe rest s := by
  exact mul_nonneg (marginal_nonneg hp rest s.1) (Finset.prod_nonneg fun i _ =>
    div_nonneg (marginal_nonneg hp _ _) (marginal_nonneg hp rest s.1))

omit [Fintype J] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J] in
private theorem copyWeights_sum_given (m : ℕ) (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (z : J) : ∑ x, copyWeights m p observe rest (z, x) = marginal rest p z := by
  change (∑ x : Fin m → A, marginal rest p z * iidWeight (conditionalWeights p observe rest z) x) = _
  rw [← Finset.mul_sum]
  by_cases hz : marginal rest p z = 0
  · simp [hz]
  · rw [iidWeight_sum _ (conditionalWeights_sum p observe rest z hz), mul_one]

omit [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J] in
private theorem copyWeights_sum (m : ℕ) (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) :
    ∑ s, copyWeights m p observe rest s = ∑ ω, p ω := by
  rw [Fintype.sum_prod_type, ← marginal_sum p rest]
  exact Finset.sum_congr rfl fun z _ => copyWeights_sum_given m p observe rest z

omit [Fintype J] [MeasurableSpace J] in
theorem probability_wordNoiseLaw (p : Ω → ℝ) (rest : Ω → J) (ν : J → Measure T)
    [∀ z, IsProbabilityMeasure (ν z)] (hp : p ∈ simplex Ω) :
    IsProbabilityMeasure (wordNoiseLaw p rest ν) := by
  let : ∀ ω, IsProbabilityMeasure ((ν ∘ rest) ω) := fun ω => inferInstanceAs
    (IsProbabilityMeasure (ν (rest ω)))
  exact probability_finiteKernelLaw p (ν ∘ rest) hp

omit [MeasurableSpace Ω] in
theorem probability_copyNoiseLaw (m : ℕ) (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (ν : J → Measure T) [∀ z, IsProbabilityMeasure (ν z)] (hp : p ∈ simplex Ω) :
    IsProbabilityMeasure (copyNoiseLaw m p observe rest ν) := by
  let : ∀ s : J × (Fin m → A), IsProbabilityMeasure (ν s.1) := fun s => inferInstance
  exact probability_finiteKernelLaw _ _ ⟨copyWeights_nonneg p hp.1 observe rest,
    (copyWeights_sum m p observe rest).trans hp.2⟩

omit [MeasurableSpace Ω] in
/-- The law of the extended experiment integrates by conditioning on the finite draw. -/
theorem integral_copyNoiseLaw {m : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T) (f : (J × (Fin m → A)) × T → ℝ)
    (hf : Measurable f) (hi : ∀ z x, Integrable (fun y => f ((z, x), y)) (ν z)) :
    (∫ y, f y ∂copyNoiseLaw m p observe rest ν) = iidAverage (marginal rest p)
      (conditionalWeights p observe rest) (fun z x => ∫ y, f ((z, x), y) ∂ν z) := by
  rw [copyNoiseLaw, integral_finiteKernelLaw _ _ (copyWeights_nonneg p hp observe rest) f hf
    (fun s => hi s.1 s.2)]
  simp only [binaryAverage, iidAverage, copyWeights, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

omit [MeasurableSpace Ω] in
/-- Dropping the replacement words recovers the joint law of the conditioning
words and the original ambient noise. -/
theorem copyNoiseLaw_map_restNoise (m : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T) :
    (copyNoiseLaw m p observe rest ν).map (fun y => (y.1.1, y.2)) =
      finiteKernelLaw (marginal rest p) ν := by
  rw [copyNoiseLaw, map_finiteKernelLaw_label _ _ Prod.fst measurable_fst]
  ext U hU
  rw [finiteKernelLaw, LupinMixture.mix_apply, LupinMixture.mix_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp only [← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => copyWeights_nonneg p hp observe rest (z, x)),
    copyWeights_sum_given]

/-- The original model has the same joint law of the conditioning words and ambient noise. -/
theorem wordNoiseLaw_map_restNoise (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (rest : Ω → J) (hr : Measurable rest) (ν : J → Measure T) :
    (wordNoiseLaw p rest ν).map (fun y => (rest y.1, y.2)) =
      finiteKernelLaw (marginal rest p) ν := by
  rw [wordNoiseLaw, map_finiteKernelLaw_label _ _ rest hr]
  ext U hU
  rw [finiteKernelLaw, LupinMixture.mix_apply, LupinMixture.mix_apply]
  have he (z : J) : ENNReal.ofReal (marginal rest p z) =
      ∑ ω, if rest ω = z then ENNReal.ofReal (p ω) else 0 := by
    unfold marginal
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split <;> simp [hp ω])]
    exact Finset.sum_congr rfl fun ω _ => by split <;> simp_all
  simp_rw [he, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Function.comp_apply]

end CopyLaw

section MatrixPairing

variable {r c T : Type*} [Fintype r] [Fintype c] [MeasurableSpace T]

/-- Sum of the entrywise products of two real matrices. -/
def matrixPairing (B M : Matrix r c ℝ) : ℝ := ∑ i, ∑ j, B i j * M i j

private theorem measurable_matrixPairing {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (B : T → Matrix r c ℝ) (M : S → Matrix r c ℝ)
    (hB : ∀ i j, Measurable (fun y => B y i j)) :
    Measurable (fun y : S × T => matrixPairing (B y.2) (M y.1)) := by
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hB i j).comp measurable_snd).mul
      ((measurable_of_finite (fun s : S => M s i j)).comp measurable_fst)

private theorem integrable_matrixPairing (ν : Measure T) (B : T → Matrix r c ℝ) (M : Matrix r c ℝ)
    (hB : ∀ i j, Integrable (fun y => B y i j) ν) :
    Integrable (fun y => matrixPairing (B y) M) ν :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hB i j).mul_const (M i j)

private theorem integral_matrixPairing (ν : Measure T) (B : T → Matrix r c ℝ) (M : Matrix r c ℝ)
    (hB : ∀ i j, Integrable (fun y => B y i j) ν) :
    (∫ y, matrixPairing (B y) M ∂ν) = matrixPairing (fun i j => ∫ y, B y i j ∂ν) M := by
  unfold matrixPairing
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => (hB i j).mul_const (M i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hB i j).mul_const (M i j))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_mul_const (M i j) (fun y => B y i j)

variable {Ω A J : Type*} [Fintype Ω] [Fintype A] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace J]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass A] [MeasurableSingletonClass J]

/-- Replacing the centered or uncentered matrix by its conditional sample mean
preserves the expectation of the matrix pairing with the ambient noise. Taking
`B y i j = δ y i * G y j` gives the pairing used in the replacement lemma. -/
theorem integral_copyNoiseLaw_matrixPairing {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T)
    (M : A → Matrix r c ℝ) (B : T → Matrix r c ℝ)
    (hB : ∀ i j, Measurable (fun y => B y i j))
    (hi : ∀ z i j, Integrable (fun y => B y i j) (ν z)) :
    (∫ y, matrixPairing (B y.2) (averageMatrix M y.1.2) ∂copyNoiseLaw m p observe rest ν) =
      ∫ y, matrixPairing (B y.2) (M (observe y.1)) ∂wordNoiseLaw p rest ν := by
  rw [integral_copyNoiseLaw p hp observe rest ν _
    (measurable_matrixPairing B (fun s : J × (Fin m → A) => averageMatrix M s.2) hB)
    (fun z x => integrable_matrixPairing (ν z) B (averageMatrix M x) (hi z))]
  rw [wordNoiseLaw, integral_finiteKernelLaw p (ν ∘ rest) hp
    (fun y : Ω × T => matrixPairing (B y.2) (M (observe y.1)))
    (measurable_matrixPairing B (M ∘ observe) hB)
    (fun ω => integrable_matrixPairing (ν (rest ω)) B (M (observe ω)) (hi (rest ω)))]
  simp only [Function.comp_apply, integral_matrixPairing _ _ _ (hi _)]
  exact conditional_iidAverage_matrix_pair hm p hp observe rest M (fun z i j => ∫ y, B y i j ∂ν z)

private theorem matrixPairing_outer_eq_bilinear (M : Matrix r c ℝ) (d : r → ℝ) (g : c → ℝ) :
    matrixPairing (fun i j => d i * g j) M = dotProduct d (M.mulVec g) := by
  simp only [matrixPairing, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The actual bilinear expectation in the replacement lemma, with integrability
supplied by the conditional second moments of the two noise vectors. -/
theorem integral_copyNoiseLaw_bilinear {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T)
    (M : A → Matrix r c ℝ) (δ : T → r → ℝ) (G : T → c → ℝ)
    (hδ : ∀ i, Measurable (fun y => δ y i)) (hG : ∀ j, Measurable (fun y => G y j))
    (hδ₂ : ∀ z i, MemLp (fun y => δ y i) 2 (ν z))
    (hG₂ : ∀ z j, MemLp (fun y => G y j) 2 (ν z)) :
    (∫ y, dotProduct (δ y.2) ((averageMatrix M y.1.2).mulVec (G y.2))
      ∂copyNoiseLaw m p observe rest ν) =
      ∫ y, dotProduct (δ y.2) ((M (observe y.1)).mulVec (G y.2)) ∂wordNoiseLaw p rest ν := by
  simpa only [matrixPairing_outer_eq_bilinear] using
    integral_copyNoiseLaw_matrixPairing hm p hp observe rest ν M (fun y i j => δ y i * G y j)
      (fun i j => (hδ i).mul (hG j)) (fun z i j => (hδ₂ z i).integrable_mul (hG₂ z j))

/-- The finite resampling bound also holds in the joint experiment that carries
the continuous noise along with the resampled words. -/
theorem integral_copyNoiseLaw_frobeniusSq_le {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T)
    [∀ z, IsProbabilityMeasure (ν z)] (σ : ℝ) (hc : SmallCorrelation σ p observe rest)
    (M : A → Matrix r c ℝ) (hcenter : ∀ i j, binaryAverage p (fun ω => M (observe ω) i j) = 0) :
    (∫ y, frobeniusSq (averageMatrix M y.1.2) ∂copyNoiseLaw m p observe rest ν) ≤
      ((m : ℝ)⁻¹ + σ ^ 2) * ∫ y, frobeniusSq (M (observe y.1)) ∂wordNoiseLaw p rest ν := by
  rw [integral_copyNoiseLaw p hp observe rest ν
    (fun y : (J × (Fin m → A)) × T => frobeniusSq (averageMatrix M y.1.2))
    ((measurable_of_finite (fun s : J × (Fin m → A) =>
      frobeniusSq (averageMatrix M s.2))).comp measurable_fst)
    (fun z x => integrable_const (frobeniusSq (averageMatrix M x)))]
  rw [wordNoiseLaw, integral_finiteKernelLaw p (ν ∘ rest) hp
    (fun y : Ω × T => frobeniusSq (M (observe y.1)))
    ((measurable_of_finite (fun ω => frobeniusSq (M (observe ω)))).comp measurable_fst)
    (fun ω => integrable_const (μ := ν (rest ω)) (frobeniusSq (M (observe ω))))]
  simpa only [integral_const, Function.comp_apply, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using
    conditional_iidAverage_frobeniusSq_le hm p hp observe rest σ hc M hcenter

end MatrixPairing

end Networks.Heat.Resample
