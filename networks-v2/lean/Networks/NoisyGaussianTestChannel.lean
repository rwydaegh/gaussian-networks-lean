import Networks.NoisyGaussianConditioning
import Networks.NoisyGaussianLaws

/-! Cut evaluations as conditional mutual informations of Gaussian variables. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open Letters.Channel (Space)
open Letters.ScoreTest (info conditionalInfo conditionalInfo_comm)
open scoped ENNReal

set_option maxHeartbeats 850000

variable {m n : ℕ}

section Conditioning

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U : Ω → Space m} {Z : Ω → Space n} {W : Ω → C}

/-- Independent conditioning and known shifts reduce a Gaussian conditional
    mutual information to the additive channel on the residuals. -/
theorem conditionalInfo_gaussian_add (B : Matrix (Fin n) (Fin m) ℝ)
    {K : Matrix (Fin m) (Fin m) ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (hD : D.PosDef)
    (hU : Measurable U) (hZ : Measurable Z) (hW : Measurable W)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) =
      (multivariateGaussian 0 K).prod (multivariateGaussian 0 D))
    (hind : IndepFun (fun ω => (U ω, Z ω)) W μ)
    {a : C → Space m} {b : C → Space n} (ha : Measurable a) (hb : Measurable b) :
    let I := conditionalInfo μ (fun ω => U ω + a (W ω))
      (fun ω => B.toEuclideanLin (U ω) + Z ω + b (W ω)) W
    I ≠ ∞ ∧ I.toReal / Real.log 2 = entropyGainBits (D + B * K * Bᵀ) D := by
  let F : Space m × Space n → Space n := fun p => B.toEuclideanLin p.1 + p.2
  let V : Ω → Space n := fun ω => F (U ω, Z ω)
  let P := (multivariateGaussian 0 K).prod (multivariateGaussian 0 D)
  have hB := B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hF : Measurable F := (hB.comp measurable_fst).add measurable_snd
  have hV : Measurable V := hF.comp (hU.prodMk hZ)
  have hV' : Measurable (fun ω => V ω + b (W ω)) := hV.add (hb.comp hW)
  have hind' : IndepFun (fun ω => (U ω, V ω)) W μ :=
    hind.comp (measurable_fst.prodMk hF) measurable_id
  have hI : conditionalInfo μ (fun ω => U ω + a (W ω)) (fun ω => V ω + b (W ω)) W =
      info P Prod.fst F := by
    rw [conditionalInfo_add_known ha hU hV' hW, conditionalInfo_comm hU hV' hW,
      conditionalInfo_add_known hb hV hU hW, conditionalInfo_comm hV hU hW,
      conditionalInfo_of_independent hU hV hW hind']
    unfold info
    have hl := hLaw.symm
    change klDiv (μ.map fun ω => (U ω, V ω)) ((μ.map U).prod (μ.map V)) =
      klDiv (P.map fun p => (p.1, F p)) ((P.map Prod.fst).prod (P.map F))
    rw [show P = μ.map (fun ω => (U ω, Z ω)) from hl,
      Measure.map_map (measurable_fst.prodMk hF) (hU.prodMk hZ),
      Measure.map_map measurable_fst (hU.prodMk hZ), Measure.map_map hF (hU.prodMk hZ)]
    rfl
  have hg := gaussian_add_info B hK hD
  intro I
  rw [show I = info P Prod.fst F from hI]
  exact hg

/-- The cut signal term with independent standard input and mixed
    destination/relay noise, after canceling the known inputs. -/
theorem signalInfo_eq (B : Matrix (Fin n) (Fin m) ℝ) (q : Fin n → Bool)
    (hU : Measurable U) (hZ : Measurable Z) (hW : Measurable W)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) =
      (multivariateGaussian 0 1).prod (multivariateGaussian 0 (noiseCov q)))
    (hind : IndepFun (fun ω => (U ω, Z ω)) W μ)
    {b : C → Space n} (hb : Measurable b) :
    let I := conditionalInfo μ U (fun ω => B.toEuclideanLin (U ω) + Z ω + b (W ω)) W
    I ≠ ∞ ∧ I.toReal / Real.log 2 = signalEntropyBits B q := by
  simpa only [add_zero, Matrix.mul_one, signalEntropyBits] using
    conditionalInfo_gaussian_add B PosSemidef.one (noiseCov_posDef q)
      hU hZ hW hLaw hind (a := fun _ => 0) measurable_const hb

end Conditioning

section Compression

variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {U Z : Ω → Space n} {W : Ω → C}

/-- Given all inputs and the complementary cut observations, the two
    compression variables reduce to the local observation noise and its
    independently quantized copy. -/
theorem compressionInfo_eq
    (hU : Measurable U) (hZ : Measurable Z) (hW : Measurable W)
    (hLaw : μ.map (fun ω => (U ω, Z ω)) =
      (multivariateGaussian 0 1).prod (multivariateGaussian 0 1))
    (hind : IndepFun (fun ω => (U ω, Z ω)) W μ)
    {a : C → Space n} (ha : Measurable a) :
    let I := conditionalInfo μ (fun ω => U ω + a (W ω))
      (fun ω => U ω + Z ω + a (W ω)) W
    I ≠ ∞ ∧ I.toReal / Real.log 2 = (n : ℝ) / 2 := by
  have hC : entropyGainBits ((1 : Matrix (Fin n) (Fin n) ℝ) + 1) 1 = (n : ℝ) / 2 := by
    simpa only [compressionEntropyBits, two_smul] using compressionEntropyBits_eq n
  simpa only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, transpose_one, hC] using
    conditionalInfo_gaussian_add (1 : Matrix (Fin n) (Fin n) ℝ) PosSemidef.one PosDef.one
      hU hZ hW hLaw hind ha ha

end Compression

/-- Selection matrix for independent quantization noises. Inactive
    coordinates, including the destination, receive no extra noise. -/
def quantizationMask (q : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => if q i then 1 else 0)

/-- Adding quantization noise selected by the mask to the independent
    physical noise gives exactly the mixed diagonal covariance. -/
theorem noiseCov_law (q : Fin n → Bool) :
    ((multivariateGaussian (0 : Space n) 1).prod (multivariateGaussian (0 : Space n) 1)).map
      (fun p => (quantizationMask q).toEuclideanLin p.1 + p.2) =
        multivariateGaussian 0 (noiseCov q) := by
  rw [gaussian_add _ PosSemidef.one PosSemidef.one]
  congr 1
  unfold quantizationMask noiseCov
  rw [Matrix.mul_one, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
  congr 1
  funext i
  cases h : q i <;> norm_num [h]

end Networks.NoisyGaussian
