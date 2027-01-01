import Networks.HeatPredictGaussian
import Networks.HeatDensityOutput
import Networks.HeatPosteriorLocalInformation
import Networks.HeatSpectralKL

/-! Predictable parts of a centered finite-law experiment. -/

noncomputable section

open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
open Networks.CoreScore Networks.Lupin Matrix Letters.Channel MeasureTheory InformationTheory ProbabilityTheory
open Networks.Posterior Networks.HeatPosterior Networks.LupinDiscrete

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V]
variable {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

/-- The labels of the other senders in the receiver neighborhood. -/
abbrev otherWords (i : V) (j : V × Bool) :=
  proj (A := Alphabet X.S) id ((senders X.E i).erase j)

/-- The L² norm of the prediction from the other senders in the neighborhood. -/
def wordPrediction (i : V) (j : V × Bool) : ℝ :=
  predictedL2 X.q (X.otherWords i j) (fun ω => X.emit j (ω j))

private theorem weighted_sum_eq_mean (f : X.Atom → Space n) :
    ∑ ω, X.q ω • f ω = mean X.q f := by
  ext k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mean_apply]

private theorem sender_mem {i j : V} (hj : j ∈ neighborhood X.E i) (b : Bool) :
    (j,b) ∈ senders X.E i := by
  simp [senders, hj]

/-- If the conditioning word is among the other words, conditioning on it
alone cannot increase the prediction norm. -/
theorem wordPrediction_coordinate_le {i : V} {j k : V × Bool}
    (hk : k ∈ senders X.E i) (hne : k ≠ j) :
    predictedL2 X.q (fun ω => ω k) (fun ω => X.emit j (ω j)) ≤ X.wordPrediction i j := by
  let k₀ : (senders X.E i).erase j := ⟨k, Finset.mem_erase.mpr ⟨hne, hk⟩⟩
  exact predictedL2_comp_le X.hq.1 (X.otherWords i j) (fun a => a k₀) _

set_option maxHeartbeats 1000000 in
private theorem observe_information_le_neighborhood (i : V) (j : V × Bool)
    (hj : j ∈ senders X.E i) :
    let g : X.Atom → Alphabet X.S j := fun ω => ω j
    entropy (marginal g X.q) + entropy (marginal (X.otherWords i j) X.q) -
      entropy (marginal (fun ω => (g ω, X.otherWords i j ω)) X.q) ≤ X.D i := by
  intro g
  have h := coordinateInformation_le_tcOn (α := X.Atom) (A := Alphabet X.S)
    id X.hq (s := senders X.E i) (i := j) hj
  exact h

set_option maxHeartbeats 2000000 in
/-- Both words at a vertex use the same capped Gaussian reference for Y. -/
theorem predictedL2_pair {i j : V} (hj : j ∈ neighborhood X.E i) :
    X.wordPrediction i (j,false) + X.wordPrediction i (j,true) ≤
      12 * (sigma ε l T * Real.sqrt (X.d j + X.w j) + Real.sqrt (X.D i)) := by
  let gA : X.Atom → Alphabet X.S (j,false) := fun ω => ω (j,false)
  let gB : X.Atom → Alphabet X.S (j,true) := fun ω => ω (j,true)
  let jA : X.Atom → (∀ k : (senders X.E i).erase (j,false), Alphabet X.S k) :=
    X.otherWords i (j,false)
  let jB : X.Atom → (∀ k : (senders X.E i).erase (j,true), Alphabet X.S k) :=
    X.otherWords i (j,true)
  have hjA := X.sender_mem hj false
  have hjB := X.sender_mem hj true
  let kA := fun a : (∀ k : (senders X.E i).erase (j,true), Alphabet X.S k) =>
    a ⟨(j,false), Finset.mem_erase.mpr ⟨by simp, hjA⟩⟩
  let kB := fun a : (∀ k : (senders X.E i).erase (j,false), Alphabet X.S k) =>
    a ⟨(j,true), Finset.mem_erase.mpr ⟨by simp, hjB⟩⟩
  have ha : (∑ ω, X.q ω • X.A j ω) = 0 :=
    (X.weighted_sum_eq_mean (X.A j)).trans (X.A_centered j)
  have hb : (∑ ω, X.q ω • X.B j ω) = 0 :=
    (X.weighted_sum_eq_mean (X.B j)).trans (X.B_centered j)
  let q : ℝ := 1 / 10
  let H := 1 + spectralCap q (X.hC j) + spectralCap q (X.hS j)
  have hq : 0 ≤ q := by norm_num [q]
  have hH : H.PosDef := (PosDef.one.add_posSemidef
    (spectralCap_posSemidef hq (X.hC j))).add_posSemidef (spectralCap_posSemidef hq (X.hS j))
  have hbnd : ‖H‖ ≤ 6 / 5 := X.cappedY_reference_norm_le j
  have hKLA : densityKL (mixtureDensity X.q (fun ω => X.A j ω + X.B j ω) 1) (gaussianDensity H) ≤
      X.d j + 2 * X.w j :=
    X.cappedY_KL_le j
  have hKLB : densityKL (mixtureDensity X.q (fun ω => X.B j ω + X.A j ω) 1) (gaussianDensity H) ≤
      X.d j + 2 * X.w j := by
    simpa only [show (fun ω => X.B j ω + X.A j ω) = (fun ω => X.A j ω + X.B j ω) from
      funext (fun ω => add_comm _ _)] using hKLA
  have hdA := X.observe_information_le_neighborhood i (j,false) hjA
  have hdB := X.observe_information_le_neighborhood i (j,true) hjB
  let R := Real.sqrt (2 * (6 / 5) * (X.d j + 2 * X.w j))
  let S := Real.sqrt (2 * (6 / 5) * X.D i)
  have hsa : PredictionSplit X.q gA jA (X.emit (j,false)) (X.B j) R S := by
    exact predictionSplit_gaussian (p := X.q) (N := (1 : Matrix (Fin n) (Fin n) ℝ)) (H := H) X.hq gA jA
      (X.emit (j,false)) (X.B j) ha hb PosDef.one hH
      (M := 6 / 5) (D := X.D i) (E := X.d j + 2 * X.w j) (by norm_num) hbnd hdA hKLA
  have hsb : PredictionSplit X.q gB jB (X.emit (j,true)) (X.A j) R S := by
    exact predictionSplit_gaussian (p := X.q) (N := (1 : Matrix (Fin n) (Fin n) ℝ)) (H := H) X.hq gB jB
      (X.emit (j,true)) (X.A j) hb ha PosDef.one hH
      (M := 6 / 5) (D := X.D i) (E := X.d j + 2 * X.w j) (by norm_num) hbnd hdB hKLB
  have hσ := X.reg.sigma_pos.le
  have hσ₂ : sigma ε l T ≤ 1 / 2 := X.reg.sigma_eps.trans (X.reg.eps_milli.trans (by norm_num))
  have hcA : SmallCorrelation (sigma ε l T) X.q gA jA := X.corr i (j,false) hjA
  have hcB : SmallCorrelation (sigma ε l T) X.q gB jB := X.corr i (j,true) hjB
  have hgA : gA = kA ∘ jB := rfl
  have hgB : gB = kB ∘ jA := rfl
  have hpair := predictedL2_pair_le (p := X.q) (R := R) (S := S)
    X.hq.1 hσ hσ₂ gA gB jA jB kA kB hgA hgB hcA hcB
    (X.emit (j,false)) (X.emit (j,true)) ha hb hsa hsb
  have hw : 0 ≤ X.w j := spectralExcess_nonneg _ _
  have hR : Real.sqrt (2 * (6 / 5) * (X.d j + 2 * X.w j)) ≤
      3 * Real.sqrt (X.d j + X.w j) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (add_nonneg (X.d_nonneg j) hw)]
      linarith only [X.d_nonneg j, hw]
  have hS : Real.sqrt (2 * (6 / 5) * X.D i) ≤ 3 * Real.sqrt (X.D i) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (X.D_nonneg i)]
      linarith only [X.D_nonneg i]
  calc
    _ ≤ 4 * (sigma ε l T * Real.sqrt (2 * (6 / 5) * (X.d j + 2 * X.w j)) +
        Real.sqrt (2 * (6 / 5) * X.D i)) := hpair
    _ ≤ 4 * (sigma ε l T * (3 * Real.sqrt (X.d j + X.w j)) + 3 * Real.sqrt (X.D i)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hR hσ) hS) (by norm_num)
    _ = _ := by ring

/-- The prediction of A from B alone, in squared norm. -/
theorem predictedL2_A_given_B_sq (i : V) :
    predictedL2 X.q (fun ω => ω (i,true)) (X.A i) ^ 2 ≤
      288 * (sigma ε l T ^ 2 * (X.d i + X.w i) + X.D i) := by
  have hii : i ∈ neighborhood X.E i := by simp [neighborhood]
  have hiB := X.sender_mem hii true
  have hcoarse : predictedL2 X.q (fun ω => ω (i,true)) (X.A i) ≤ X.wordPrediction i (i,false) :=
    X.wordPrediction_coordinate_le hiB (by simp)
  let a := sigma ε l T * Real.sqrt (X.d i + X.w i)
  let b := Real.sqrt (X.D i)
  have hbound : predictedL2 X.q (fun ω => ω (i,true)) (X.A i) ≤ 12 * (a + b) := by
    have h := X.predictedL2_pair hii
    have hB : 0 ≤ X.wordPrediction i (i,true) := predictedL2_nonneg _ _ _
    change X.wordPrediction i (i,false) + X.wordPrediction i (i,true) ≤ 12 * (a + b) at h
    linarith only [h, hB, hcoarse]
  have hw : 0 ≤ X.w i := spectralExcess_nonneg _ _
  have hsq := pow_le_pow_left₀ (predictedL2_nonneg X.q (fun ω => ω (i,true)) (X.A i)) hbound 2
  calc
    _ ≤ 144 * (a + b) ^ 2 := by simpa only [mul_pow, show (12 : ℝ) ^ 2 = 144 by norm_num] using hsq
    _ ≤ 288 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    _ = _ := by
      dsimp [a, b]
      rw [mul_pow, Real.sq_sqrt (add_nonneg (X.d_nonneg i) hw),
        Real.sq_sqrt (X.D_nonneg i)]

end Networks.Heat.Experiment
