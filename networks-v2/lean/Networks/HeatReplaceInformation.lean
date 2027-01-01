import Networks.HeatReplaceResampleInfo
import Networks.HeatPosteriorLocalInformation
import Networks.HeatReplaceFirstRest

/-! Information bounds for a local word and observations of its neighbors. -/

noncomputable section

open scoped BigOperators Classical ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory

namespace Networks.HeatReplace

open Posterior HeatPosterior LupinDiscrete Heat.Resample

section Finite

variable {Ω A J T G : Type*} [Fintype Ω] [Fintype A] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace T] [MeasurableSpace G]

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem mixture_marginal {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) {B : Type*}
    [Fintype B] (f : Ω → B) (P : B → Measure T) :
    LupinMixture.mix (marginal f p) P = LupinMixture.mix p (fun x => P (f x)) := by
  have he (y : B) : ENNReal.ofReal (marginal f p y) =
      ∑ x, if f x = y then ENNReal.ofReal (p x) else 0 := by
    unfold marginal
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => by split <;> simp [hp x])]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp_all
  ext s hs
  rw [LupinMixture.mix_apply, LupinMixture.mix_apply]
  simp_rw [he, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem finite_pair_divergence {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (a : Ω → A) (j : Ω → J) :
    let R := (law p).map (fun x => (a x, j x))
    klDiv R ((R.map Prod.fst).prod (R.map Prod.snd)) =
      ENNReal.ofReal (entropy (marginal a p) + entropy (marginal j p) -
        entropy (marginal (fun x => (a x, j x)) p)) := by
  dsimp only
  let r := marginal (fun x => (a x, j x)) p
  have hr : r ∈ simplex (A × J) :=
    ⟨marginal_nonneg hp.1 _, (marginal_sum p _).trans hp.2⟩
  rw [map_law_eq_law_marginal hp (measurable_of_finite _),
    map_law_eq_law_marginal hr measurable_fst,
    map_law_eq_law_marginal hr measurable_snd, klDiv_law_prod_marginal hr]
  simp only [r, marginal_comp, Function.comp_def]

/-- Observing a function of the other words cannot increase the information
between a given word and those words. -/
theorem finite_label_function_information_le {p : Ω → ℝ} (hp : p ∈ simplex Ω)
    (a : Ω → A) (j : Ω → J) {g : J → G} (hg : Measurable g) :
    klDiv ((law p).map (fun x => (a x, g (j x))))
        (((law p).map a).prod ((law p).map (g ∘ j))) ≤
      ENNReal.ofReal (entropy (marginal a p) + entropy (marginal j p) -
        entropy (marginal (fun x => (a x, j x)) p)) := by
  let R := (law p).map (fun x => (a x, j x))
  have hpair : Measurable (fun x => (a x, j x)) := measurable_of_finite _
  let : IsProbabilityMeasure (law p) := law_probability hp
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hmap : Measurable (Prod.map (id : A → A) g) := measurable_id.prodMap hg
  have h := klDiv_map_le R ((R.map Prod.fst).prod (R.map Prod.snd)) hmap
  rw [finite_pair_divergence hp a j] at h
  rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id] at h
  dsimp only [R] at h
  rw [Measure.map_map hmap hpair, Measure.map_map measurable_fst hpair,
    Measure.map_map measurable_snd hpair] at h
  change klDiv ((law p).map (fun x => (a x, g (j x))))
    (((law p).map a).prod (((law p).map j).map g)) ≤ _ at h
  rwa [Measure.map_map hg (measurable_of_finite j)] at h

/-- A word and a noisy observation generated from its neighbors have no more
information than the word and the neighbors. -/
theorem wordNoise_information_le {p : Ω → ℝ} (hp : p ∈ simplex Ω) (a : Ω → A) (j : Ω → J)
    (ν : J → Measure T) [∀ z, IsProbabilityMeasure (ν z)] {g : T → G} (hg : Measurable g) :
    let M := wordNoiseLaw p j ν
    klDiv (M.map (fun y => (a y.1, g y.2)))
        ((M.map (fun y => a y.1)).prod (M.map (fun y => g y.2))) ≤
      ENNReal.ofReal (entropy (marginal a p) + entropy (marginal j p) -
        entropy (marginal (fun x => (a x, j x)) p)) := by
  let R := (law p).map (fun x => (a x, j x))
  let M := wordNoiseLaw p j ν
  let K : Kernel J G := Kernel.ofFunOfCountable (fun z => (ν z).map g)
  let φ (y : Ω × T) := (a y.1, g y.2)
  have hφ : Measurable φ := ((measurable_of_finite a).comp measurable_fst).prodMk
    (hg.comp measurable_snd)
  let : IsProbabilityMeasure (law p) := law_probability hp
  let : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
  let : IsMarkovKernel K := ⟨fun z =>
    (Measure.isProbabilityMeasure_map_iff (μ := ν z) hg.aemeasurable).2 inferInstance⟩
  have hpush : M.map φ = (Kernel.id ∥ₖ K) ∘ₘ R := by
    dsimp only [M, R]
    rw [wordNoiseLaw, finiteKernelLaw, map_mix _ _ hφ,
      map_law_eq_law_marginal hp (measurable_of_finite _), comp_law_eq_mix,
      mixture_marginal hp.1]
    congr 1
    funext x
    rw [Measure.map_map hφ measurable_prodMk_left, Kernel.parallelComp_apply, Kernel.id_apply,
      Measure.dirac_prod]
    change (ν (j x)).map _ = (((ν (j x)).map g).map (Prod.mk (a x)))
    rw [Measure.map_map measurable_prodMk_left hg]
    rfl
  have ha : M.map (fun y => a y.1) = R.map Prod.fst := by
    rw [← show (M.map φ).map Prod.fst = M.map (fun y => a y.1) from
      Measure.map_map measurable_fst hφ, hpush, parallel_id_map_fst]
  have hg' : M.map (fun y => g y.2) = K ∘ₘ R.map Prod.snd := by
    rw [← show (M.map φ).map Prod.snd = M.map (fun y => g y.2) from
      Measure.map_map measurable_snd hφ, hpush, parallel_id_map_snd]
  change klDiv (M.map φ) ((M.map (fun y => a y.1)).prod (M.map (fun y => g y.2))) ≤ _
  rw [hpush, ha, hg', Measure.prod_comp_right, ← finite_pair_divergence hp a j]
  exact klDiv_comp_right_le R ((R.map Prod.fst).prod (R.map Prod.snd)) (Kernel.id ∥ₖ K)

end Finite

end Networks.HeatReplace

namespace Networks.Heat.Experiment

open CoreScore Lupin Posterior HeatPosterior LupinDiscrete Heat.Resample HeatReplace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

/-- Local total correlation bounds the information between A's label and the
other labels in the neighborhood. -/
theorem local_A_rest_information_le (i : V) :
    let a : X.Atom → Alphabet X.S (i, false) := fun x => x (i, false)
    let j := X.rest i
    entropy (marginal a X.q) + entropy (marginal j X.q) -
        entropy (marginal (fun x => (a x, j x)) X.q) ≤ X.D i := by
  have hi : (i, false) ∈ senders X.E i := by simp [senders, neighborhood]
  exact coordinateInformation_le_tcOn (A := Alphabet X.S) id X.hq hi

/-- The local total correlation bound after replacing the other local words
by any measurable function of their labels. -/
theorem local_A_local_function_information_le (i : V) {G : Type*} [MeasurableSpace G]
    {g : X.Rest i → G} (hg : Measurable g) :
    let a : X.Atom → Alphabet X.S (i, false) := fun x => x (i, false)
    let j := X.rest i
    klDiv ((law X.q).map (fun x => (a x, g (j x))))
        (((law X.q).map a).prod ((law X.q).map (g ∘ j))) ≤ ENNReal.ofReal (X.D i) :=
  (finite_label_function_information_le X.hq (fun x => x (i, false)) (X.rest i) hg).trans
    (ENNReal.ofReal_le_ofReal (X.local_A_rest_information_le i))

/-- The local word and its neighbors satisfy the same information bound when
mutual information is expressed as relative entropy. -/
theorem local_A_rest_klDiv_prod_le (i : V) :
    klDiv ((law X.q).map (fun x => (x (i, false), X.rest i x)))
        (((law X.q).map (fun x => x (i, false))).prod ((law X.q).map (X.rest i))) ≤
      ENNReal.ofReal (X.D i) :=
  X.local_A_local_function_information_le i (g := id) measurable_id

/-- The hard A label and the physical interfering word have mutual information
at most the total correlation of the receiver's sender neighborhood. -/
theorem local_A_interference_information_le (i : V) :
    klDiv ((law X.q).map (fun x => (x (i, false), X.L i x)))
        (((law X.q).map (fun x => x (i, false))).prod ((law X.q).map (X.L i))) ≤
      ENNReal.ofReal (X.D i) := by
  rw [X.L_eq_restInterference]
  exact X.local_A_local_function_information_le i (measurable_of_finite (X.restInterference i))

/-- The bound on local total correlation survives the first coupling, whose
conditional noise law depends only on the other words' labels. -/
theorem local_A_wordNoise_information_le (i : V) {U G : Type*} [MeasurableSpace U]
    [MeasurableSpace G] (ν : X.Rest i → Measure U)
    [∀ j, IsProbabilityMeasure (ν j)] {g : U → G} (hg : Measurable g) :
    let M := wordNoiseLaw X.q (X.rest i) ν
    klDiv (M.map (fun y => (y.1 (i, false), g y.2)))
        ((M.map (fun y => y.1 (i, false))).prod (M.map (fun y => g y.2))) ≤
      ENNReal.ofReal (X.D i) :=
  (wordNoise_information_le X.hq (fun x => x (i, false)) (X.rest i) ν hg).trans
    (ENNReal.ofReal_le_ofReal (X.local_A_rest_information_le i))

/-- Repeated conditional copies of the A label reveal at most the number of
copies times the neighborhood's total correlation. -/
theorem local_A_copyNoise_information_le (i : V) {m : ℕ} {U G : Type*} [MeasurableSpace U]
    [MeasurableSpace G] (ν : X.Rest i → Measure U)
    [∀ j, IsProbabilityMeasure (ν j)] {g : U → G} (hg : Measurable g) :
    let M := copyNoiseLaw m X.q (fun x => x (i, false)) (X.rest i) ν
    klDiv (M.map (fun y => (y.1.2, g y.2)))
        ((M.map (fun y => y.1.2)).prod (M.map (fun y => g y.2))) ≤
      ENNReal.ofReal ((m : ℝ) * X.D i) :=
  (copyNoiseLaw_map_klDiv_prod_le (m := m) X.hq (fun x => x (i, false)) (X.rest i) ν hg).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (X.local_A_rest_information_le i)
      (Nat.cast_nonneg m)))

end Networks.Heat.Experiment
