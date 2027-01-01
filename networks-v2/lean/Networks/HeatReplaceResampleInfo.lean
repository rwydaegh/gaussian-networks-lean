import Networks.HeatReplaceResampleKernel
import Networks.HeatPosteriorEntropy
import Networks.LupinDiscrete
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! The mutual information cost of conditional iid copies. -/

noncomputable section

open scoped BigOperators Classical
open Finset
open Networks.Posterior Networks.HeatPosterior

namespace Networks.Heat.Resample

variable {A J B Ω : Type*} [Fintype A] [Fintype J] [Fintype B] [Fintype Ω]

private def jointWeight (r : J → ℝ) (q : J → B → ℝ) (xz : B × J) : ℝ :=
  r xz.2 * q xz.2 xz.1

private theorem average_jointWeight (r : J → ℝ) (q : J → B → ℝ) (f : B × J → ℝ) :
    binaryAverage (jointWeight r q) f =
      binaryAverage r (fun z => binaryAverage (q z) (fun x => f (x, z))) := by
  simp only [binaryAverage, Fintype.sum_prod_type, jointWeight, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem entropy_jointWeight (r : J → ℝ) (q : J → B → ℝ)
    (hq : ∀ z, r z ≠ 0 → ∑ x, q z x = 1) :
    entropy (jointWeight r q) = entropy r + ∑ z, r z * entropy (q z) := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : r z = 0
  · simp [jointWeight, hz]
  · simp only [jointWeight, Real.negMulLog_mul, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hq z hz, one_mul]

private theorem marginal_snd_jointWeight (r : J → ℝ) (q : J → B → ℝ)
    (hq : ∀ z, r z ≠ 0 → ∑ x, q z x = 1) :
    marginal Prod.snd (jointWeight r q) = r := by
  funext z
  have h := average_jointWeight r q (fun xz => if xz.2 = z then 1 else 0)
  rw [show binaryAverage (jointWeight r q) (fun xz => if xz.2 = z then 1 else 0) =
      marginal Prod.snd (jointWeight r q) z by simp [binaryAverage, marginal, mul_ite]]
    at h
  rw [h]
  simp only [binaryAverage]
  rw [Finset.sum_eq_single z]
  · simp only [ite_true, mul_one]
    by_cases hz : r z = 0
    · simp [hz]
    · rw [hq z hz, mul_one]
  · intro j _ hj
    simp [hj]
  · simp

private theorem entropy_iidWeight {m : ℕ} (q : A → ℝ) (hq : ∑ a, q a = 1) :
    entropy (iidWeight (m := m) q) = (m : ℝ) * entropy q := by
  have hf (x : Fin m → A) :
      Real.negMulLog (iidWeight q x) = ∑ i, iidWeight q x * (-Real.log (q (x i))) := by
    by_cases hx : iidWeight q x = 0
    · simp [hx]
    · have hp : ∀ i ∈ (univ : Finset (Fin m)), q (x i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hx
      simp only [Real.negMulLog, ← Finset.mul_sum, Finset.sum_neg_distrib,
        mul_neg, neg_mul, iidWeight, Real.log_prod hp]
  calc
    _ = ∑ i : Fin m, binaryAverage (iidWeight q) (fun x => -Real.log (q (x i))) := by
      simp only [entropy, hf, binaryAverage]
      exact Finset.sum_comm
    _ = ∑ _ : Fin m, entropy q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coordinate_mean q (fun a => -Real.log (q a)) hq i]
      simp only [binaryAverage, entropy, Real.negMulLog, mul_neg, neg_mul]
    _ = _ := by simp [nsmul_eq_mul]

/-- Joint probability weights of the conditional copies and the conditioning word. -/
def conditionalIidWeight {m : ℕ} (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (xz : (Fin m → A) × J) : ℝ :=
  jointWeight (marginal rest p) (fun z => iidWeight (conditionalWeights p observe rest z)) xz

omit [Fintype J] in
private theorem conditional_iid_sum {m : ℕ} (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J)
    (z : J) (hz : marginal rest p z ≠ 0) :
    ∑ x : Fin m → A, iidWeight (conditionalWeights p observe rest z) x = 1 :=
  iidWeight_sum _ (conditionalWeights_sum p observe rest z hz)

/-- The conditioning word has its original marginal under the resampling law. -/
theorem conditionalIidWeight_rest {m : ℕ} (p : Ω → ℝ) (observe : Ω → A) (rest : Ω → J) :
    marginal Prod.snd (conditionalIidWeight (m := m) p observe rest) = marginal rest p :=
  marginal_snd_jointWeight _ _ (conditional_iid_sum p observe rest)

/-- The conditional copies and the conditioning word form a probability law. -/
theorem conditionalIidWeight_mem_simplex {m : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (observe : Ω → A) (rest : Ω → J) :
    conditionalIidWeight (m := m) p observe rest ∈ simplex ((Fin m → A) × J) := by
  constructor
  · intro xz
    apply mul_nonneg (marginal_nonneg hp.1 _ _)
    apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (marginal_nonneg hp.1 _ _) (marginal_nonneg hp.1 _ _)
  · rw [← marginal_sum _ Prod.snd, conditionalIidWeight_rest, marginal_sum]
    exact hp.2

private theorem jointWeight_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (observe : Ω → A) (rest : Ω → J) :
    jointWeight (marginal rest p) (conditionalWeights p observe rest) =
      marginal (fun x => (observe x, rest x)) p := by
  funext z
  have h := mean_conditional p hp observe rest (fun a j => if (a, j) = z then 1 else 0)
  rw [← average_jointWeight (marginal rest p) (conditionalWeights p observe rest)
    (fun xz => if xz = z then 1 else 0)] at h
  have hl : binaryAverage (jointWeight (marginal rest p) (conditionalWeights p observe rest))
      (fun xz => if xz = z then 1 else 0) =
        jointWeight (marginal rest p) (conditionalWeights p observe rest) z := by
    simp [binaryAverage, mul_ite]
  rw [← hl, h]
  unfold binaryAverage marginal
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (observe x, rest x) = z <;> simp [hx]

/-- Each draw has the original word marginal, even when taken jointly with the
other conditional copies and the conditioning word. -/
theorem conditionalIidWeight_coordinate {m : ℕ} {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (observe : Ω → A) (rest : Ω → J) (i : Fin m) :
    marginal (fun x : Fin m → A => x i) (marginal Prod.fst (conditionalIidWeight p observe rest)) =
      marginal observe p := by
  funext a
  rw [marginal_comp]
  let f : A → ℝ := fun a' => if a' = a then 1 else 0
  have h := average_jointWeight (marginal rest p)
    (fun z => iidWeight (conditionalWeights p observe rest z))
    (fun xz : (Fin m → A) × J => f (xz.1 i))
  have hs : binaryAverage (marginal rest p)
      (fun z => binaryAverage (iidWeight (conditionalWeights p observe rest z))
        (fun x : Fin m → A => f (x i))) =
      binaryAverage (marginal rest p) (fun z => binaryAverage (conditionalWeights p observe rest z) f) := by
    unfold binaryAverage
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : marginal rest p z = 0
    · simp [hz]
    · have hmean := coordinate_mean _ f (conditionalWeights_sum p observe rest z hz) i
      unfold binaryAverage at hmean
      exact congrArg (fun t => marginal rest p z * t) hmean
  rw [hs, mean_conditional p hp observe rest (fun a _ => f a)] at h
  simpa [binaryAverage, marginal, f, Function.comp_def, conditionalIidWeight, mul_ite] using h

/-- The copies' information about the conditioning word costs at most one copy
of the original mutual information per draw. -/
theorem conditionalIid_information_le {m : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (observe : Ω → A) (rest : Ω → J) :
    let r := conditionalIidWeight (m := m) p observe rest
    entropy (marginal Prod.fst r) + entropy (marginal Prod.snd r) - entropy r ≤
      (m : ℝ) * (entropy (marginal observe p) + entropy (marginal rest p) -
        entropy (marginal (fun x => (observe x, rest x)) p)) := by
  dsimp only
  let r := conditionalIidWeight (m := m) p observe rest
  let q := conditionalWeights p observe rest
  let pJ := marginal rest p
  have hr := conditionalIidWeight_mem_simplex (m := m) hp observe rest
  have hc : marginal Prod.fst r ∈ simplex (Fin m → A) :=
    ⟨marginal_nonneg hr.1 _, (marginal_sum r _).trans hr.2⟩
  have hmarg : entropy (marginal Prod.fst r) ≤ (m : ℝ) * entropy (marginal observe p) := by
    have h := totalCorrelation_nonneg (id : (Fin m → A) → (Fin m → A)) Function.injective_id hc
    unfold totalCorrelation at h
    simp only [id_eq, conditionalIidWeight_coordinate hp.1 observe rest,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r] at h
    exact sub_nonneg.mp h
  have hcond : (∑ z, pJ z * entropy (iidWeight (m := m) (q z))) =
      (m : ℝ) * ∑ z, pJ z * entropy (q z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : pJ z = 0
    · simp [hz]
    · rw [entropy_iidWeight _ (conditionalWeights_sum p observe rest z hz)]
      ring
  have hsingle : entropy (marginal (fun x => (observe x, rest x)) p) =
      entropy pJ + ∑ z, pJ z * entropy (q z) := by
    rw [← jointWeight_conditional hp.1 observe rest]
    exact entropy_jointWeight pJ q (conditionalWeights_sum p observe rest)
  have htuple : entropy r = entropy pJ + (m : ℝ) * ∑ z, pJ z * entropy (q z) := by
    change entropy (jointWeight pJ (fun z => iidWeight (q z))) = _
    rw [entropy_jointWeight _ _ (conditional_iid_sum p observe rest), hcond]
  rw [show conditionalIidWeight (m := m) p observe rest = r from rfl,
    conditionalIidWeight_rest, htuple, hsingle]
  change entropy (marginal Prod.fst r) + entropy pJ -
    (entropy pJ + (m : ℝ) * ∑ z, pJ z * entropy (q z)) ≤ _
  linarith only [hmarg]

section Kernel

open MeasureTheory ProbabilityTheory InformationTheory LupinDiscrete
open scoped ENNReal ProbabilityTheory

variable [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The finite pair law's divergence from its product of marginals is the
mutual information in Shannon entropy form. -/
theorem klDiv_law_prod_marginal {r : B × J → ℝ} (hr : r ∈ simplex (B × J)) :
    klDiv (law r) ((law (marginal Prod.fst r)).prod (law (marginal Prod.snd r))) =
      ENNReal.ofReal (entropy (marginal Prod.fst r) + entropy (marginal Prod.snd r) - entropy r) := by
  let a := marginal Prod.fst r
  let b := marginal Prod.snd r
  let R := law r
  let Q := (law a).prod (law b)
  let : IsProbabilityMeasure R := law_probability hr
  let : IsProbabilityMeasure (law a) := law_probability
    (⟨marginal_nonneg hr.1 _, (marginal_sum r _).trans hr.2⟩ : a ∈ simplex B)
  let : IsProbabilityMeasure (law b) := law_probability
    (⟨marginal_nonneg hr.1 _, (marginal_sum r _).trans hr.2⟩ : b ∈ simplex J)
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((law a).prod (law b)))
  have hmass (x : B × J) : mass Q x = a x.1 * b x.2 := by
    obtain ⟨i, j⟩ := x
    unfold mass Q
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    exact congrArg₂ (· * ·) (congrFun (mass_law (marginal_nonneg hr.1 Prod.fst)) i)
      (congrFun (mass_law (marginal_nonneg hr.1 Prod.snd)) j)
  have hsupport (x : B × J) (hx : r x ≠ 0) : a x.1 ≠ 0 ∧ b x.2 ≠ 0 :=
    ⟨fun h => hx (eq_zero_of_marginal_eq_zero hr.1 h rfl),
      fun h => hx (eq_zero_of_marginal_eq_zero hr.1 h rfl)⟩
  have hac : R ≪ Q := by
    intro s hs
    rw [← R.tsum_indicator_apply_singleton s (Set.to_countable s).measurableSet,
      tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ s
    · have hq : Q {x} = 0 :=
        le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans_eq hs)
      have hzero : r x = 0 := by
        by_contra hn
        have h := hsupport x hn
        have hm : mass Q x = 0 := by simp [mass, measureReal_def, hq]
        exact (mul_ne_zero h.1 h.2) ((hmass x).symm.trans hm)
      simp [hx, R, law_apply_singleton, hzero]
    · simp [hx]
  have hfin : klDiv R Q ≠ ∞ := by
    apply klDiv_ne_top hac
    rw [← Measure.sum_smul_dirac R]
    exact integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable
  have hterm (x : B × J) :
      r x * Real.log (r x / mass Q x) =
        r x * (-Real.log (a x.1)) + r x * (-Real.log (b x.2)) - Real.negMulLog (r x) := by
    by_cases hx : r x = 0
    · simp [hx]
    · obtain ⟨ha, hb⟩ := hsupport x hx
      rw [hmass, Real.log_div hx (mul_ne_zero ha hb), Real.log_mul ha hb]
      unfold Real.negMulLog
      ring
  have he := toReal_klDiv_eq_sum R Q hac
  rw [show mass R = r from mass_law hr.1] at he
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← marginal_sum_mul r Prod.fst (fun x => -Real.log (a x)),
    ← marginal_sum_mul r Prod.snd (fun x => -Real.log (b x))] at he
  change klDiv R Q = _
  rw [← ENNReal.ofReal_toReal hfin, he]
  congr 1
  simp [entropy, a, b, Real.negMulLog, neg_mul, mul_neg]

omit [Fintype B] in
private theorem marginal_mem_simplex {T : Type*} [Fintype T] {U : Type*} [Fintype U]
    {r : T → ℝ} (hr : r ∈ simplex T) (g : T → U) : marginal g r ∈ simplex U :=
  ⟨marginal_nonneg hr.1 g, (marginal_sum r g).trans hr.2⟩

/-- A further observation sampled from the conditioning word by a Markov
kernel cannot increase the mutual information cost of conditional copies. -/
theorem conditionalIid_klDiv_comp_right_le {G : Type*} [MeasurableSpace G]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ} {p : Ω → ℝ}
    (hp : p ∈ simplex Ω) (observe : Ω → A) (rest : Ω → J)
    (K : Kernel J G) [IsMarkovKernel K] :
    let r := conditionalIidWeight (m := m) p observe rest
    klDiv ((Kernel.id ∥ₖ K) ∘ₘ law r)
        ((law (marginal Prod.fst r)).prod (K ∘ₘ law (marginal rest p))) ≤
      ENNReal.ofReal ((m : ℝ) * (entropy (marginal observe p) + entropy (marginal rest p) -
        entropy (marginal (fun x => (observe x, rest x)) p))) := by
  dsimp only
  let r := conditionalIidWeight (m := m) p observe rest
  have hr : r ∈ simplex ((Fin m → A) × J) := conditionalIidWeight_mem_simplex hp observe rest
  let R := law r
  let P := law (marginal Prod.fst r)
  let Q := law (marginal Prod.snd r)
  let : IsProbabilityMeasure R := law_probability hr
  let : IsProbabilityMeasure P := law_probability (marginal_mem_simplex hr Prod.fst)
  let : IsProbabilityMeasure Q := law_probability (marginal_mem_simplex hr Prod.snd)
  have hQ : Q = law (marginal rest p) := congrArg law (conditionalIidWeight_rest p observe rest)
  change klDiv ((Kernel.id ∥ₖ K) ∘ₘ R) (P.prod (K ∘ₘ law (marginal rest p))) ≤ _
  rw [← hQ, Measure.prod_comp_right]
  exact (klDiv_comp_right_le R (P.prod Q) (Kernel.id ∥ₖ K)).trans
    ((klDiv_law_prod_marginal hr).trans_le
      (ENNReal.ofReal_le_ofReal (conditionalIid_information_le (m := m) hp observe rest)))

end Kernel

section CopyNoise

open MeasureTheory ProbabilityTheory InformationTheory LupinDiscrete
open scoped ENNReal ProbabilityTheory

/-- Applying a kernel to a finite input law forms a mixture of its conditional laws. -/
theorem comp_law_eq_mix {S T : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace T]
    (r : S → ℝ) (K : Kernel S T) :
    K ∘ₘ law r = LupinMixture.mix r (fun x => K x) := by
  ext s hs
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs, LupinMixture.mix_apply]
  simp [law_apply_singleton, smul_apply, smul_eq_mul, tsum_fintype]

/-- Marginalization of finite masses agrees with measure push-forward. -/
theorem map_law_eq_law_marginal {S T : Type*} [Fintype S] [Fintype T]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
    [MeasurableSingletonClass T] {r : S → ℝ} (hr : r ∈ simplex S) {g : S → T}
    (hg : Measurable g) :
    (law r).map g = law (marginal g r) := by
  let : IsProbabilityMeasure (law r) := law_probability hr
  rw [← law_mass ((law r).map g), mass_map (law r) hg, mass_law hr.1]

theorem parallel_id_map_fst {S T G : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace G] (R : Measure (S × T)) (K : Kernel T G) [IsMarkovKernel K] :
    ((Kernel.id ∥ₖ K) ∘ₘ R).map Prod.fst = R.map Prod.fst := by
  rw [Measure.map_bind (Kernel.aemeasurable _) measurable_fst.aemeasurable]
  simp_rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.map_fst_prod, measure_univ, one_smul]
  exact Measure.bind_dirac_eq_map R measurable_fst

theorem parallel_id_map_snd {S T G : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace G] (R : Measure (S × T)) (K : Kernel T G) [IsMarkovKernel K] :
    ((Kernel.id ∥ₖ K) ∘ₘ R).map Prod.snd = K ∘ₘ R.map Prod.snd := by
  rw [Measure.map_bind (Kernel.aemeasurable _) measurable_snd.aemeasurable]
  simp_rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.map_snd_prod, measure_univ, one_smul]
  exact (Measure.bind_map measurable_snd.aemeasurable K.aemeasurable).symm

variable {T : Type*} [MeasurableSpace T] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Keeping the copies and the ambient observation in the resampling experiment
is a Markov push-forward of the finite law of the copies and conditioning word. -/
theorem copyNoiseLaw_map_copy_noise_eq {m : ℕ} (p : Ω → ℝ)
    (observe : Ω → A) (rest : Ω → J) (K : Kernel J T) [IsMarkovKernel K] :
    (copyNoiseLaw m p observe rest K).map (fun y => (y.1.2, y.2)) =
      (Kernel.id ∥ₖ K) ∘ₘ law (conditionalIidWeight (m := m) p observe rest) := by
  have hmap : Measurable (fun y : (J × (Fin m → A)) × T => (y.1.2, y.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  rw [copyNoiseLaw, finiteKernelLaw, map_mix _ _ hmap, comp_law_eq_mix]
  simp_rw [Measure.map_map hmap measurable_prodMk_left,
    Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]
  ext s hs
  rw [LupinMixture.mix_apply, LupinMixture.mix_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The conditional copies in the ambient resampling experiment have information
about the ambient observation bounded by the number of copies times the original
information between a single word and its conditioning words. -/
theorem copyNoiseLaw_klDiv_prod_le {m : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T)
    [∀ j, IsProbabilityMeasure (ν j)] :
    let M := (copyNoiseLaw m p observe rest ν).map (fun y => (y.1.2, y.2))
    klDiv M ((M.map Prod.fst).prod (M.map Prod.snd)) ≤
      ENNReal.ofReal ((m : ℝ) * (entropy (marginal observe p) + entropy (marginal rest p) -
        entropy (marginal (fun x => (observe x, rest x)) p))) := by
  dsimp only
  let K : Kernel J T := Kernel.ofFunOfCountable ν
  let : IsMarkovKernel K := ⟨fun z => inferInstanceAs (IsProbabilityMeasure (ν z))⟩
  let M := (copyNoiseLaw m p observe rest K).map (fun y => (y.1.2, y.2))
  change klDiv M ((M.map Prod.fst).prod (M.map Prod.snd)) ≤ _
  rw [show M = _ from copyNoiseLaw_map_copy_noise_eq p observe rest K,
    parallel_id_map_fst, parallel_id_map_snd,
    map_law_eq_law_marginal (conditionalIidWeight_mem_simplex hp observe rest) measurable_fst,
    map_law_eq_law_marginal (conditionalIidWeight_mem_simplex hp observe rest) measurable_snd,
    conditionalIidWeight_rest]
  exact conditionalIid_klDiv_comp_right_le hp observe rest K

/-- The same information bound holds for a measurable function of the ambient
observation, with the two factors of the reference measure given by the
corresponding marginals of the resampling experiment. -/
theorem copyNoiseLaw_map_klDiv_prod_le {G : Type*} [MeasurableSpace G]
    {m : ℕ} {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (observe : Ω → A) (rest : Ω → J) (ν : J → Measure T)
    [∀ j, IsProbabilityMeasure (ν j)] {g : T → G} (hg : Measurable g) :
    let M := copyNoiseLaw m p observe rest ν
    klDiv (M.map (fun y => (y.1.2, g y.2)))
        ((M.map (fun y => y.1.2)).prod (M.map (fun y => g y.2))) ≤
      ENNReal.ofReal ((m : ℝ) * (entropy (marginal observe p) + entropy (marginal rest p) -
        entropy (marginal (fun x => (observe x, rest x)) p))) := by
  let M := copyNoiseLaw m p observe rest ν
  let f (y : (J × (Fin m → A)) × T) := (y.1.2, y.2)
  let N := M.map f
  have hf : Measurable f := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let : IsProbabilityMeasure M := probability_copyNoiseLaw m p observe rest ν hp
  let : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hmap : Measurable (Prod.map (id : (Fin m → A) → Fin m → A) g) :=
    measurable_id.prodMap hg
  have h := klDiv_map_le N ((N.map Prod.fst).prod (N.map Prod.snd)) hmap
  have hr : ((N.map Prod.fst).prod (N.map Prod.snd)).map (Prod.map id g) =
      (M.map (fun y => y.1.2)).prod (M.map (fun y => g y.2)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
    dsimp only [N]
    rw [Measure.map_map measurable_fst hf, Measure.map_map measurable_snd hf,
      Measure.map_map hg (measurable_snd.comp hf)]
    rfl
  rw [hr, show N.map (Prod.map id g) = M.map (fun y => (y.1.2, g y.2)) from
    Measure.map_map hmap hf] at h
  exact h.trans (copyNoiseLaw_klDiv_prod_le (m := m) hp observe rest ν)

end CopyNoise

end Networks.Heat.Resample
