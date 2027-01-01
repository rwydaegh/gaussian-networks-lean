import Networks.NoisyPathChecks
import Letters.PackingLLN
import Letters.RadialMoment

/-! The silent block gives a strictly positive energy margin for every
fixed active block count. Only the marginal law of each input is used. -/

noncomputable section

namespace Networks.NoisyPath

open Letters.Channel Letters.RadialMoment MeasureTheory ProbabilityTheory NoisyCode Filter
open scoped ENNReal Topology

def powerTail (b n : ℕ) : ℝ≥0∞ :=
  (stdGaussian (Space n)) {x | budget b n < ‖x‖ ^ 2}

theorem powerTail_tendsto (b : ℕ) : Tendsto (powerTail b) atTop (𝓝 0) := by
  let f := fun x : Space 1 => ‖x‖ ^ 2
  let a := 1 + 1 / ((b : ℝ) + 1)
  have hf : Measurable f := measurable_id.norm.pow_const 2
  have hi : Integrable f (stdGaussian (Space 1)) := integrable_norm_moment (Space 1) 1
  have he : (∫ x, f x ∂stdGaussian (Space 1)) = 1 := by
    simpa [f, Space, radial_succ, radial] using gaussian_norm_moment (Space 1) 1
  have ha : (∫ x, f x ∂stdGaussian (Space 1)) < a := by
    rw [he]
    exact lt_add_of_pos_right _ (by positivity)
  have ht := Letters.PackingLLN.upper hf hi ha
  apply (ENNReal.tendsto_toReal_zero_iff
    (show ∀ n, powerTail b n ≠ ∞ from fun n => measure_ne_top _ _)).mp
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have h : (Measure.pi (fun _ : Fin n => stdGaussian (Space 1))).real
      {x | (n : ℝ) * a < ∑ j, f (x j)} = (powerTail b (n*1)).toReal := by
    unfold powerTail
    have hm : MeasurableSet {x : Space (n*1) | budget b (n*1) < ‖x‖ ^ 2} :=
      measurableSet_lt measurable_const (measurable_id.norm.pow_const 2)
    rw [← (measurePreserving_packBlock (b := n) (n := 1)).measure_preimage hm.nullMeasurableSet]
    unfold Measure.real
    refine congrArg ENNReal.toReal (congrArg _ ?_)
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, packBlock,
      Letters.Operational.norm_flatten_sq, budget, f, a, mul_one]
  rw [Nat.mul_one] at h
  exact h

variable {ι : Type} [Fintype ι]

theorem powerOK_failure_le {n : ℕ} (μ : Measure (ScoreInput ι n))
    (hs : MeasurePreserving Prod.fst μ (stdGaussian (Space n)))
    (hr : ∀ i, MeasurePreserving (fun x => x.2.1 i) μ (stdGaussian (Space n))) (b : ℕ) :
    μ {x | ¬ powerOK b x} ≤ powerTail b n + (Fintype.card ι : ℝ≥0∞) * powerTail b n := by
  let E := {x : Space n | budget b n < ‖x‖ ^ 2}
  have hm : MeasurableSet E := measurableSet_lt measurable_const (measurable_id.norm.pow_const 2)
  have he : {x : ScoreInput ι n | ¬ powerOK b x} ⊆
      Prod.fst ⁻¹' E ∪ ⋃ i, (fun x : ScoreInput ι n => x.2.1 i) ⁻¹' E := by
    intro x hx
    by_cases h : ‖x.1‖ ^ 2 ≤ budget b n
    · by_contra hn
      exact hx ⟨h, fun i => le_of_not_gt fun hi => hn (Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩))⟩
    · exact Or.inl (lt_of_not_ge h)
  refine (measure_mono he).trans ((measure_union_le _ _).trans (add_le_add
    (hs.measure_preimage hm.nullMeasurableSet).le ((measure_iUnion_le _).trans ?_)))
  rw [tsum_fintype]
  simp only [fun i => (hr i).measure_preimage hm.nullMeasurableSet, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact le_rfl

theorem powerOK_tendsto (μ : ∀ n : ℕ, Measure (ScoreInput ι n))
    (hs : ∀ n, MeasurePreserving Prod.fst (μ n) (stdGaussian (Space n)))
    (hr : ∀ n i, MeasurePreserving (fun x => x.2.1 i) (μ n) (stdGaussian (Space n)))
    (b : ℕ) : Tendsto (fun n => μ n {x | ¬ powerOK b x}) atTop (𝓝 0) := by
  have h := powerTail_tendsto b
  have h' := ENNReal.Tendsto.const_mul (a := (Fintype.card ι : ℝ≥0∞)) h (Or.inr (by finiteness))
  have ht := h.add h'
  rw [mul_zero, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => powerOK_failure_le _ (hs n) (hr n) b)

end Networks.NoisyPath
