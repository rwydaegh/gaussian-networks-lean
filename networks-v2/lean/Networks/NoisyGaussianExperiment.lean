import Networks.NoisyGaussianTestChannel

/-! Independent Gaussian inputs, observations and relay quantizers under
one common law for both information terms of a cut. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open Letters.ScoreTest (conditionalInfo)
open scoped ENNReal

set_option maxHeartbeats 850000

/-- The four gain blocks needed for the received and compressed observations
    on the two sides of a cut. The destination appears only among the `n`
    outside observations. -/
structure CutExperiment (m n k l : ℕ) where
  crossing : Matrix (Fin n) (Fin m) ℝ
  outsideKnown : Matrix (Fin n) (Fin l) ℝ
  insideFromCut : Matrix (Fin k) (Fin m) ℝ
  insideFromOther : Matrix (Fin k) (Fin l) ℝ
  quantized : Fin n → Bool

namespace CutExperiment

variable {m n k l : ℕ} (C : CutExperiment m n k l)

/-- Coordinates are inside inputs, outside effective noise, outside inputs,
    inside physical noise, and inside quantization noise. -/
abbrev Sample (m n k l : ℕ) := ((Space m × Space n) × Space l) × (Space k × Space k)

/-- All five factors are independent. `noiseCov_law` gives the realization of
    the outside effective noise from physical noise and relay quantizers. -/
def law : Measure (Sample m n k l) :=
  (((multivariateGaussian (0 : Space m) 1).prod
    (multivariateGaussian (0 : Space n) (noiseCov C.quantized))).prod
    (multivariateGaussian (0 : Space l) 1)).prod
  ((multivariateGaussian (0 : Space k) 1).prod (multivariateGaussian (0 : Space k) 1))

instance law_probability : IsProbabilityMeasure C.law := by unfold law; infer_instance

abbrev inputCut (w : Sample m n k l) : Space m := w.1.1.1
abbrev inputOther (w : Sample m n k l) : Space l := w.1.2
abbrev effectiveNoise (w : Sample m n k l) : Space n := w.1.1.2
abbrev observationNoise (w : Sample m n k l) : Space k := w.2.1
abbrev quantizationNoise (w : Sample m n k l) : Space k := w.2.2

/-- The outside observations consist of the raw destination and the other
    compressed relay observations. -/
def outsideObs (w : Sample m n k l) : Space n :=
  C.crossing.toEuclideanLin (inputCut w) + effectiveNoise w +
    C.outsideKnown.toEuclideanLin (inputOther w)

/-- Physical observations inside the cut, with no observation at the source. -/
def insideObs (w : Sample m n k l) : Space k :=
  observationNoise w + (C.insideFromCut.toEuclideanLin (inputCut w) +
    C.insideFromOther.toEuclideanLin (inputOther w))

/-- The test channel adds independent unit Gaussian noise to each relay
    observation inside the cut. -/
def insideQuantized (w : Sample m n k l) : Space k :=
  observationNoise w + quantizationNoise w + (C.insideFromCut.toEuclideanLin (inputCut w) +
    C.insideFromOther.toEuclideanLin (inputOther w))

/-- Compression conditions on all inputs and the complementary cut observations. -/
def compressionSide (w : Sample m n k l) : Space m × Space l × Space n :=
  (inputCut w, inputOther w, C.outsideObs w)

def signalInfo : ℝ≥0∞ := conditionalInfo C.law inputCut C.outsideObs inputOther

def compressionInfo : ℝ≥0∞ :=
  conditionalInfo C.law C.insideObs C.insideQuantized C.compressionSide

/-- Signal mutual information under the common Gaussian test law. -/
theorem signalInfo_value : C.signalInfo ≠ ∞ ∧
    C.signalInfo.toReal / Real.log 2 = signalEntropyBits C.crossing C.quantized := by
  have hU : Measurable (@inputCut m n k l) := measurable_fst.fst.fst
  have hZ : Measurable (@effectiveNoise m n k l) := measurable_fst.fst.snd
  have hW : Measurable (@inputOther m n k l) := measurable_fst.snd
  have hLaw : C.law.map (fun w => (inputCut w, effectiveNoise w)) =
      (multivariateGaussian 0 1).prod (multivariateGaussian 0 (noiseCov C.quantized)) := by
    change C.law.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, law,
      measurePreserving_fst.map_eq, measurePreserving_fst.map_eq]
  have hind : IndepFun (fun w => (inputCut w, effectiveNoise w)) inputOther C.law := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hZ).aemeasurable hW.aemeasurable).2
    change C.law.map Prod.fst = (C.law.map (Prod.fst ∘ Prod.fst)).prod
      (C.law.map (Prod.snd ∘ Prod.fst))
    rw [← Measure.map_map measurable_fst measurable_fst,
      ← Measure.map_map measurable_snd measurable_fst, law,
      measurePreserving_fst.map_eq, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  exact signalInfo_eq C.crossing C.quantized hU hZ hW hLaw hind
    C.outsideKnown.toEuclideanLin.continuous_of_finiteDimensional.measurable

/-- Compression mutual information under the same Gaussian test law. -/
theorem compressionInfo_value : C.compressionInfo ≠ ∞ ∧
    C.compressionInfo.toReal / Real.log 2 = (k : ℝ) / 2 := by
  have hb := C.crossing.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hd := C.outsideKnown.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hg := C.insideFromCut.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hh := C.insideFromOther.toEuclideanLin.continuous_of_finiteDimensional.measurable
  let Side : (Space m × Space n) × Space l → Space m × Space l × Space n :=
    fun p => (p.1.1, p.2, C.crossing.toEuclideanLin p.1.1 + p.1.2 + C.outsideKnown.toEuclideanLin p.2)
  have hSide : Measurable Side := measurable_fst.fst.prodMk
    (measurable_snd.prodMk (((hb.comp measurable_fst.fst).add measurable_fst.snd).add
      (hd.comp measurable_snd)))
  have hW : Measurable C.compressionSide := hSide.comp measurable_fst
  have hU : Measurable (@observationNoise m n k l) := measurable_snd.fst
  have hZ : Measurable (@quantizationNoise m n k l) := measurable_snd.snd
  have hl : C.law.map (fun w => (observationNoise w, quantizationNoise w)) =
      (multivariateGaussian 0 1).prod (multivariateGaussian 0 1) := by
    change C.law.map Prod.snd = _
    rw [law, measurePreserving_snd.map_eq]
  have h : IndepFun C.compressionSide (fun w => (observationNoise w, quantizationNoise w)) C.law := by
    change IndepFun (fun w => Side w.1) (fun w => id w.2) C.law
    unfold law
    exact indepFun_prod hSide measurable_id
  let a : Space m × Space l × Space n → Space k :=
    fun p => C.insideFromCut.toEuclideanLin p.1 + C.insideFromOther.toEuclideanLin p.2.1
  have ha : Measurable a := (hg.comp measurable_fst).add (hh.comp measurable_snd.fst)
  have he := compressionInfo_eq (μ := C.law) hU hZ hW hl h.symm (a := a) ha
  exact he

/-- Gaussian single-letter noisy-network-coding cut score, in bits. -/
def score : ℝ := (C.signalInfo.toReal - C.compressionInfo.toReal) / Real.log 2

/-- The two actual conditional informations give a cut score within half a
    bit per node of the independent-input cut determinant. -/
theorem score_lower (hkm : k ≤ m) :
    CutUpper.gaussianBits (1 + C.crossing * C.crossingᵀ) - ((m : ℝ) + n) / 2 ≤ C.score := by
  rw [score, sub_div, C.signalInfo_value.2, C.compressionInfo_value.2, ← compressionEntropyBits_eq]
  exact signal_sub_compression_lower C.crossing C.quantized hkm

end CutExperiment

end Networks.NoisyGaussian
