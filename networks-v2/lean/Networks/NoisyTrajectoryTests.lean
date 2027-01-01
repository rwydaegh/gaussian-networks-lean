import Networks.NoisyTrajectoryGaussian
import Networks.NoisyPackingLetters
import Networks.NoisyPathEnergy

/-! On independent ideal blocks all finitely many lower-tail tests pass
with high probability, as do the energy checks. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode NoisyPacking NoisyCover Filter
open scoped ENNReal NNReal Classical Topology

variable {ι : Type} [Fintype ι] {n b : ℕ} (H : FullRelayChannel ι)

theorem coord_eq (w : Description ι n) (j : Fin n) :
    coord (input H (ideal (test H) w)) j = scalarInput H (letter w j) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    have hz : H.gain i i = 0 := by
      by_contra h
      exact (lt_irrefl _) (H.acyclic i i h)
    simp [coord, input, ideal, test, observe, letter, rawCoord, scalarInput, scalarResidual, hz,
      WithLp.ofLp_sum, Finset.sum_apply]
  · simp [coord, input, receive, ideal, letter, rawCoord, scalarInput, WithLp.ofLp_sum, Finset.sum_apply]

variable (f : Finset ι → ScalarInput ι → ℝ) (q : Finset ι → ℝ)

def cutFailure (S : Finset ι) (n : ℕ) :=
  gaussianTarget H n {x | blockScore f S x < (n : ℝ) * q S}

theorem cutFailure_tendsto (S : Finset ι) (hf : Measurable (f S))
    (hi : Integrable (f S ∘ scalarInput H) (letterLaw ι))
    (hq : q S < ∫ w, f S (scalarInput H w) ∂letterLaw ι) :
    Tendsto (cutFailure H f q S) atTop (𝓝 0) := by
  let g := f S ∘ scalarInput H
  have hg : Measurable g := hf.comp (measurable_scalarInput H)
  let A (n : ℕ) := {w : Fin n → Letter ι | ∑ j, g (w j) < (n : ℝ) * q S}
  have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_lt
    (Finset.measurable_fun_sum _ fun j _ => hg.comp (measurable_pi_apply j)) measurable_const
  have he (n : ℕ) : cutFailure H f q S n = (Measure.pi fun _ : Fin n => letterLaw ι) (A n) := by
    have hB : MeasurableSet {x : ScoreInput ι n | blockScore f S x < (n : ℝ) * q S} :=
      measurableSet_lt (Finset.measurable_fun_sum _ fun j _ => hf.comp (measurable_coord j))
        measurable_const
    unfold cutFailure
    rw [← (measurePreserving_target H).measure_preimage hB.nullMeasurableSet,
      ← (measurePreserving_letter ι n).measure_preimage (hm n).nullMeasurableSet]
    congr 1
    ext w
    simp only [A, g, Set.mem_preimage, Set.mem_ofPred, Function.comp_apply, blockScore, coord_eq]
  rw [funext he]
  exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
    (Letters.PackingLLN.lower hg hi hq)

def badBlock (b n : ℕ) : Set (ScoreInput ι n) :=
  {x | ¬ ((∀ S, (n : ℝ) * q S ≤ blockScore f S x) ∧ NoisyPath.powerOK b x)}

theorem measurableSet_pass (hf : ∀ S, Measurable (f S)) (n : ℕ) :
    MeasurableSet {x : ScoreInput ι n | ∀ S, (n : ℝ) * q S ≤ blockScore f S x} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun S => measurableSet_le measurable_const (measurable_blockScore hf S)

theorem measurableSet_badBlock (hf : ∀ S, Measurable (f S)) (b n : ℕ) :
    MeasurableSet (badBlock f q b n) :=
  ((measurableSet_pass f q hf n).inter (NoisyPath.measurableSet_powerOK b)).compl

theorem badBlock_tendsto (b : ℕ) (hf : ∀ S, Measurable (f S))
    (hi : ∀ S, Integrable (f S ∘ scalarInput H) (letterLaw ι))
    (hq : ∀ S, q S < ∫ w, f S (scalarInput H w) ∂letterLaw ι) :
    Tendsto (fun n => gaussianTarget H n (badBlock f q b n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∑ S, cutFailure H f q S n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset (Finset ι))
      (fun S _ => cutFailure_tendsto H f q S (hf S) (hi S) (hq S))
  have h2 := NoisyPath.powerOK_tendsto (gaussianTarget H) (source_target H) (relay_target H) b
  have ht := h1.add h2
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  let B (S : Finset ι) := {x : ScoreInput ι n | blockScore f S x < (n : ℝ) * q S}
  have hs : badBlock f q b n ⊆ (⋃ S, B S) ∪ {x | ¬ NoisyPath.powerOK b x} := by
    intro x hx
    by_cases h : NoisyPath.powerOK b x
    · left
      by_contra hh
      exact hx ⟨fun S => le_of_not_gt fun hlt => hh (Set.mem_iUnion.mpr ⟨S, hlt⟩), h⟩
    · exact Or.inr h
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  exact (measure_iUnion_le B).trans_eq (tsum_fintype _)

end Networks.NoisyTrajectory
