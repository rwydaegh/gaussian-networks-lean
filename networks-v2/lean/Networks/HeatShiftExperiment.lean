import Networks.HeatShiftWarmup
import Networks.HeatShiftJoint
import Networks.HeatSplitLaw
import Networks.HeatSpectralKL
import Networks.HeatDensityOutput
import Mathlib.Probability.Independence.Basic

/-! The preliminary B and W comparisons for the finite experiment in the
weak-observation argument. -/

noncomputable section

namespace Networks.Heat.Experiment

open MeasureTheory ProbabilityTheory InformationTheory Matrix CoreScore Lupin
open Letters.Channel (Space)
open LupinDiscrete (law Alphabet)
open scoped Classical ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

/-- The transmitter's B word and its companion observation W under fresh unit noise. -/
def bwLaw (i : V) : Measure (Space n × Space n) :=
  ((law X.q).prod (stdGaussian (Space n))).map (fun p => (X.B i p.1, X.A i p.1 + p.2))

instance (i : V) : IsProbabilityMeasure (X.bwLaw i) := by
  have : IsProbabilityMeasure (law X.q) := LupinDiscrete.law_probability X.hq
  unfold bwLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (((measurable_of_finite (X.B i)).comp measurable_fst).prodMk
      (((measurable_of_finite (X.A i)).comp measurable_fst).add measurable_snd)).aemeasurable).2
    inferInstance

private theorem bw_measurable (i : V) :
    Measurable (fun p : X.Atom × Space n => (X.B i p.1, X.A i p.1 + p.2)) :=
  ((measurable_of_finite (X.B i)).comp measurable_fst).prodMk
    (((measurable_of_finite (X.A i)).comp measurable_fst).add measurable_snd)

@[simp] theorem bwLaw_fst (i : V) : (X.bwLaw i).fst = (law X.q).map (X.B i) := by
  have : IsProbabilityMeasure (law X.q) := LupinDiscrete.law_probability X.hq
  change (((law X.q).prod (stdGaussian (Space n))).map _).map Prod.fst = _
  rw [Measure.map_map measurable_fst (X.bw_measurable i)]
  change ((law X.q).prod (stdGaussian (Space n))).map (X.B i ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_of_finite _) measurable_fst, measurePreserving_fst.map_eq]

private theorem std_sample_measure (f : X.Atom → Space n) :
    ((law X.q).prod (stdGaussian (Space n))).map (fun p => f p.1 + p.2) =
      Capacity.NoiseComparison.densityMeasure (mixtureDensity X.q f 1) := by
  have hf : Measurable f := measurable_of_finite _
  have he := Measure.map_prod_map (law X.q) (stdGaussian (Space n)) hf measurable_id
  rw [Measure.map_id] at he
  rw [← Split.mixture_law X.hq f, he, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  rfl

@[simp] theorem bwLaw_snd (i : V) : (X.bwLaw i).snd =
    Capacity.NoiseComparison.densityMeasure (mixtureDensity X.q (X.A i) 1) := by
  change (((law X.q).prod (stdGaussian (Space n))).map _).map Prod.snd = _
  rw [Measure.map_map measurable_snd (X.bw_measurable i)]
  exact X.std_sample_measure (X.A i)

theorem bwLaw_add (i : V) : (X.bwLaw i).map (fun p => p.1 + p.2) =
    Capacity.NoiseComparison.densityMeasure (mixtureDensity X.q (fun ω => X.A i ω + X.B i ω) 1) := by
  rw [bwLaw, Measure.map_map (by fun_prop) (X.bw_measurable i)]
  rw [show (fun p : Space n × Space n => p.1 + p.2) ∘
      (fun p : X.Atom × Space n => (X.B i p.1, X.A i p.1 + p.2)) =
      (fun p : X.Atom × Space n => (X.A i p.1 + X.B i p.1) + p.2) from by
    funext p
    simp only [Function.comp_apply]
    abel]
  exact X.std_sample_measure (fun ω => X.A i ω + X.B i ω)

private theorem entropy_fintype_irrel {U : Type} (p : U → ℝ) (F G : Fintype U) :
    @Posterior.entropy U F p = @Posterior.entropy U G p := by
  obtain rfl := Subsingleton.elim F G
  rfl

set_option maxHeartbeats 900000 in
private theorem ab_input_information_le (i : V) :
    let A := (law X.q).map (fun ω => (X.A i ω, X.B i ω))
    klDiv A (A.fst.prod A.snd) ≤ ENNReal.ofReal (X.D i) := by
  intro A
  let S := senders X.E i
  let a : S := ⟨(i, false), by simp [S, senders, neighborhood]⟩
  let b : S := ⟨(i, true), by simp [S, senders, neighborhood]⟩
  have hab : a ≠ b := by
    intro h
    have hb := congrArg (fun p : S => p.1.2) h
    simp [a, b] at hb
  let U := (j : S) → Alphabet X.S j
  let P := HeatPosterior.proj (A := Alphabet X.S) id S
  let μ := (law X.q).map P
  let f : U → Space n := fun u => X.emit a (u a)
  let g : U → Space n := fun u => X.emit b (u b)
  let φ : U → Space n × Space n := fun u => (f u, g u)
  have hP : Measurable P := measurable_of_finite _
  have hf : Measurable f := measurable_of_finite _
  have hg : Measurable g := measurable_of_finite _
  have hφ : Measurable φ := hf.prodMk hg
  have : IsProbabilityMeasure (law X.q) := LupinDiscrete.law_probability X.hq
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have hA : A = μ.map φ := by
    dsimp only [μ]
    rw [Measure.map_map hφ hP]
    rfl
  let ν := fun j : S => μ.map (Function.eval j)
  have hν (j : S) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).2 inferInstance
  have hI : iIndepFun (fun j : S => (Function.eval j : U → Alphabet X.S j)) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hfg : IndepFun f g (Measure.pi ν) :=
    (hI.indepFun hab).comp (measurable_of_finite _) (measurable_of_finite _)
  have hmap : (Measure.pi ν).map φ = A.fst.prod A.snd := by
    rw [hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, hA]
    have hfa : (Measure.pi ν).map f = μ.map f := by
      have hm : Measurable (X.emit a) := measurable_of_finite _
      calc
        _ = (((Measure.pi ν).map (Function.eval a)).map (X.emit a)) :=
          (Measure.map_map hm (measurable_pi_apply a)).symm
        _ = (ν a).map (X.emit a) := by rw [(measurePreserving_eval ν a).map_eq]
        _ = _ := Measure.map_map hm (measurable_pi_apply a)
    have hgb : (Measure.pi ν).map g = μ.map g := by
      have hm : Measurable (X.emit b) := measurable_of_finite _
      calc
        _ = (((Measure.pi ν).map (Function.eval b)).map (X.emit b)) :=
          (Measure.map_map hm (measurable_pi_apply b)).symm
        _ = (ν b).map (X.emit b) := by rw [(measurePreserving_eval ν b).map_eq]
        _ = _ := Measure.map_map hm (measurable_pi_apply b)
    rw [hfa, hgb]
    change _ = ((μ.map φ).map Prod.fst).prod ((μ.map φ).map Prod.snd)
    rw [Measure.map_map measurable_fst hφ, Measure.map_map measurable_snd hφ]
    rfl
  have hd : ScalarIC.totalCorrelation μ = ENNReal.ofReal (X.D i) := by
    rw [← ENNReal.ofReal_toReal (LupinDiscrete.totalCorrelation_ne_top μ),
      LupinDiscrete.totalCorrelation_eq]
    congr 1
    have hm : LupinDiscrete.mass μ = Posterior.marginal P X.q := by
      rw [LupinDiscrete.mass_map _ hP, LupinDiscrete.mass_law X.hq.1]
    rw [hm]
    unfold Experiment.D tcOn HeatPosterior.entOn
    dsimp only [P, S]
    simp only [HeatPosterior.marginal_comp, Function.comp_def, Function.eval, HeatPosterior.proj, id_eq]
    congr 1
    · refine Finset.sum_bij (fun j _ => j.val) (fun j _ => j.property) ?_ ?_ ?_
      · intro a _ b _ he
        exact Subtype.ext he
      · intro j hj
        exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
      · intro j _
        rfl
    · apply entropy_fintype_irrel
  rw [← hmap, hA, ← hd]
  exact klDiv_map_le μ (Measure.pi ν) hφ

private theorem bwLaw_eq_smooth_ab (i : V) :
    let A := (law X.q).map (fun ω => (X.A i ω, X.B i ω))
    X.bwLaw i = (smoothFirst (stdGaussian (Space n)) A).map Prod.swap := by
  intro A
  rw [smoothFirst_eq_map_prod, Measure.map_map measurable_swap (by fun_prop), bwLaw]
  have hm : Measurable (fun ω : X.Atom => (X.A i ω, X.B i ω)) := measurable_of_finite _
  have he := Measure.map_prod_map (law X.q) (stdGaussian (Space n)) hm measurable_id
  rw [Measure.map_id] at he
  change _ = (( (law X.q).map _).prod (stdGaussian (Space n))).map _
  rw [he, Measure.map_map (by fun_prop) (hm.prodMap measurable_id)]
  rfl

theorem bwLaw_information_le (i : V) :
    klDiv (X.bwLaw i) ((X.bwLaw i).fst.prod (X.bwLaw i).snd) ≤ ENNReal.ofReal (X.D i) := by
  let A := (law X.q).map (fun ω => (X.A i ω, X.B i ω))
  have : IsProbabilityMeasure (law X.q) := LupinDiscrete.law_probability X.hq
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite _).aemeasurable).2 inferInstance
  let J := smoothFirst (stdGaussian (Space n)) A
  have he : X.bwLaw i = J.map Prod.swap := X.bwLaw_eq_smooth_ab i
  have hfst : (X.bwLaw i).fst = J.snd := by
    rw [he]
    change (J.map Prod.swap).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hsnd : (X.bwLaw i).snd = J.fst := by
    rw [he]
    change (J.map Prod.swap).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_swap]
    rfl
  rw [hfst, hsnd, ← Measure.prod_swap (μ := J.fst) (ν := J.snd), he]
  exact (klDiv_map_le J (J.fst.prod J.snd) measurable_swap).trans
    ((klDiv_smoothFirst_prod_le _ A).trans (X.ab_input_information_le i))

/-- Covariance of the capped Gaussian W reference. -/
abbrev wRefCov (i : V) : Matrix (Fin n) (Fin n) ℝ :=
  1 + spectralCap (1 / 10) (X.hC i)

/-- Covariance of the B reference after adding variance-three noise. -/
abbrev warmBRefCov (i : V) : Matrix (Fin n) (Fin n) ℝ :=
  (3 : ℝ) • 1 + spectralCap (1 / 10) (X.hS i)

theorem bwLaw_W_reference_le (i : V) :
    klDiv (X.bwLaw i).snd (multivariateGaussian 0 (X.wRefCov i)) ≤
      ENNReal.ofReal (X.e i + 2 * X.w i) := by
  have hH : (X.wRefCov i).PosDef := PosDef.one.add_posSemidef
    (spectralCap_posSemidef (by norm_num) (X.hC i))
  obtain ⟨hfin, he⟩ := mixture_density_klDiv (X.A i) PosDef.one 0 hH X.hq.1 X.hq.2
  rw [bwLaw_snd, ← ENNReal.ofReal_toReal hfin, he]
  simp only [sub_zero]
  exact ENNReal.ofReal_le_ofReal (X.cappedW_KL_le i)

theorem bwLaw_Y_reference_le (i : V) :
    klDiv ((X.bwLaw i).map (fun p => p.1 + p.2))
      (multivariateGaussian 0 (X.wRefCov i + spectralCap (1 / 10) (X.hS i))) ≤
        ENNReal.ofReal (X.d i + 2 * X.w i) := by
  have hH : (X.wRefCov i + spectralCap (1 / 10) (X.hS i)).PosDef :=
    (PosDef.one.add_posSemidef (spectralCap_posSemidef (by norm_num) (X.hC i))).add_posSemidef
      (spectralCap_posSemidef (by norm_num) (X.hS i))
  obtain ⟨hfin, he⟩ := mixture_density_klDiv (fun ω => X.A i ω + X.B i ω)
    PosDef.one 0 hH X.hq.1 X.hq.2
  rw [bwLaw_add, ← ENNReal.ofReal_toReal hfin, he]
  simp only [sub_zero]
  exact ENNReal.ofReal_le_ofReal (X.cappedY_KL_le i)

private theorem bwLaw_W_conditional_reference_le (i : V) :
    klDiv (X.bwLaw i) ((X.bwLaw i).fst.prod (multivariateGaussian 0 (X.wRefCov i))) ≤
      ENNReal.ofReal (X.e i + 2 * X.w i) + ENNReal.ofReal (X.D i) := by
  rw [klDiv_pair_product, klDiv_self, zero_add]
  exact add_le_add (X.bwLaw_W_reference_le i) (X.bwLaw_information_le i)

/-- The B observation with noise variance three has small divergence from
its capped Gaussian reference. -/
theorem warmB_reference_le (i : V) :
    klDiv (gaussianSmooth ((3 : ℝ) • 1) (X.bwLaw i).fst)
      (multivariateGaussian 0 (X.warmBRefCov i)) ≤
        ENNReal.ofReal (X.d i + 2 * X.w i) + ENNReal.ofReal (11 / 10) *
          (ENNReal.ofReal (X.e i + 2 * X.w i) + ENNReal.ofReal (X.D i)) := by
  let C := spectralCap (1 / 10) (X.hC i)
  let S := spectralCap (1 / 10) (X.hS i)
  let R : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1 - C
  have hRlower : (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ R := by
    apply Matrix.le_iff.mpr
    have hc : ((1 / 10 : ℝ) • 1 - C).PosSemidef :=
      Matrix.le_iff.mp (spectralCap_le_identity _ (X.hC i))
    have he : R - (1 : ℝ) • 1 = ((1 / 10 : ℝ) • 1 - C) + (9 / 10 : ℝ) • 1 := by
      dsimp only [R]
      module
    rw [he]
    exact hc.add (PosSemidef.one.smul (by norm_num))
  have hR : R.PosDef := by
    have he : (1 : Matrix (Fin n) (Fin n) ℝ) + (R - (1 : ℝ) • 1) = R := by
      rw [one_smul]
      abel
    rw [← he]
    exact PosDef.one.add_posSemidef (Matrix.le_iff.mp hRlower)
  have hW : (X.wRefCov i).PosDef := PosDef.one.add_posSemidef
    (spectralCap_posSemidef (by norm_num) (X.hC i))
  have hY : (X.wRefCov i + S).PosSemidef := hW.posSemidef.add
    (spectralCap_posSemidef (by norm_num) (X.hS i))
  have h := klDiv_gaussianSmooth_first_le hW hR hY zero_lt_one hRlower (X.bwLaw i)
  have hWadd : X.wRefCov i + R = (3 : ℝ) • 1 := by
    change (1 + C) + ((2 : ℝ) • 1 - C) = _
    module
  have hYadd : X.wRefCov i + S + R = X.warmBRefCov i := by
    change _ = (3 : ℝ) • 1 + S
    rw [add_right_comm, hWadd]
  rw [hWadd, hYadd, div_one] at h
  exact h.trans (add_le_add (X.bwLaw_Y_reference_le i)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (X.cappedW_reference_norm_le i))
      (X.bwLaw_W_conditional_reference_le i)))

/-- The joint `(B + G₃, W)` divergence used in the two-observation proof. -/
theorem warmBW_reference_le (i : V) :
    klDiv (smoothFirst (multivariateGaussian 0 ((3 : ℝ) • 1)) (X.bwLaw i))
      ((multivariateGaussian 0 (X.warmBRefCov i)).prod (multivariateGaussian 0 (X.wRefCov i))) ≤
        ENNReal.ofReal (X.d i + 2 * X.w i) + ENNReal.ofReal (11 / 10) *
          (ENNReal.ofReal (X.e i + 2 * X.w i) + ENNReal.ofReal (X.D i)) +
          ENNReal.ofReal (X.e i + 2 * X.w i) + ENNReal.ofReal (X.D i) := by
  exact (klDiv_smoothFirst_reference_le _ _ _ (X.bwLaw i)).trans
    (add_le_add (add_le_add (X.warmB_reference_le i) (X.bwLaw_W_reference_le i))
      (X.bwLaw_information_le i))

end Networks.Heat.Experiment
