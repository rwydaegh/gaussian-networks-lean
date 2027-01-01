import Networks.HeatSpectralKL
import Networks.HeatSplitIncomingLaw
import Networks.HeatTransportKnothe

/-! Marginal KL budget for the auxiliary observation retaining three
more units of independent Gaussian noise. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory ProbabilityTheory InformationTheory
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal

variable {n : ℕ} {Ω : Type*} [Fintype Ω]

/-- The law of Y' = A + B + G_4. -/
def faintRetainedMeasure (p : Ω → ℝ) (A B : Ω → Space n) : Measure (Space n) :=
  densityMeasure (mixtureDensity p (fun ω => A ω + B ω) ((4 : ℝ) • 1))

/-- The reference law of Y' for separate reference covariances C and S. -/
def faintRetainedReference (C S : Matrix (Fin n) (Fin n) ℝ) : Measure (Space n) :=
  multivariateGaussian 0 (((3 : ℝ) • 1 + S) + (1 + C))

private theorem faintRetainedMeasure_eq {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (A B : Ω → Space n) :
    gaussianSmooth ((3 : ℝ) • 1) (densityMeasure (mixtureDensity p
      (fun ω => A ω + B ω) 1)) = faintRetainedMeasure p A B := by
  have h := gaussianSmooth_scaled_mixture (fun ω => A ω + B ω)
    Matrix.PosDef.one hp 1
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3))
  simp only [one_smul, pow_two, mul_one] at h
  rw [show (fun x : Space n => x) = id from rfl, Measure.map_id] at h
  simpa only [faintRetainedMeasure,
    show (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • 1 = (4 : ℝ) • 1 by module] using h

private theorem faintRetainedReference_eq {C S : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hS : S.PosSemidef) :
    gaussianSmooth ((3 : ℝ) • 1) (multivariateGaussian 0 (1 + C + S)) =
      faintRetainedReference C S := by
  have h := gaussianSmooth_scaled_gaussian (0 : Space n)
    ((Matrix.PosSemidef.one.add hC).add hS) 1
    (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 3))
  simp only [one_smul, pow_two, mul_one] at h
  rw [show (fun x : Space n => x) = id from rfl, Measure.map_id] at h
  have hc : (1 : Matrix (Fin n) (Fin n) ℝ) + C + S + (3 : ℝ) • 1 =
        ((3 : ℝ) • 1 + S) + (1 + C) := by abel
  rw [hc] at h
  exact h

/-- Adding the common noise to Y preserves its capped reference bound. -/
theorem faintRetained_kl_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (A B : Ω → Space n) {C S : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.PosSemidef) (hS : S.PosSemidef) :
    klDiv (faintRetainedMeasure p A B) (faintRetainedReference C S) ≤
      ENNReal.ofReal (densityKL (mixtureDensity p (fun ω => A ω + B ω) 1)
        (gaussianDensity (1 + C + S))) := by
  let μ := densityMeasure (mixtureDensity p (fun ω => A ω + B ω) 1)
  let ν := multivariateGaussian (0 : Space n) (1 + C + S)
  let : IsProbabilityMeasure μ :=
    mixtureDensity_isProbabilityMeasure _ Matrix.PosDef.one hp hp1
  obtain ⟨hfin, heq⟩ := mixture_density_klDiv (fun ω => A ω + B ω) Matrix.PosDef.one 0
    ((Matrix.PosDef.one.add_posSemidef hC).add_posSemidef hS) hp hp1
  have hdpi := klDiv_addNoise_le (multivariateGaussian (0 : Space n) ((3 : ℝ) • 1)) μ ν
  change klDiv (gaussianSmooth ((3 : ℝ) • 1) μ) (gaussianSmooth ((3 : ℝ) • 1) ν) ≤
    klDiv μ ν at hdpi
  rw [← faintRetainedMeasure_eq hp A B, ← faintRetainedReference_eq hC hS]
  simp only [sub_zero] at heq
  exact hdpi.trans_eq (by rw [← heq, ENNReal.ofReal_toReal hfin])

namespace Experiment

open CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

/-- The retained marginal contributes only d + 2w to the joint estimate. -/
theorem faintRetained_kl_budget (i : V) :
    klDiv (faintRetainedMeasure X.q (X.A i) (X.B i))
      (faintRetainedReference (spectralCap (1 / 10) (X.hC i)) (spectralCap (1 / 10) (X.hS i))) ≤
        ENNReal.ofReal (X.d i + 2 * X.w i) := by
  refine (faintRetained_kl_le X.hq.1 X.hq.2 (X.A i) (X.B i)
    (spectralCap_posSemidef (by norm_num) (X.hC i))
    (spectralCap_posSemidef (by norm_num) (X.hS i))).trans ?_
  exact ENNReal.ofReal_le_ofReal (X.cappedY_KL_le i)

end Experiment
end Networks.Heat
