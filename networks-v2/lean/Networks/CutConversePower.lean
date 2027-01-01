import Networks.FullRelayModel
import Networks.EnumOuterBook

/-! The law of all transmitter inputs at a uniformly sampled channel use. -/

noncomputable section

namespace Networks.FullRelayChannel

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- Source and relay inputs at time `t` on a common sample. -/
def inputAt (t : Fin n) (w : c.Sample) (i : Option ι) : ℝ :=
  match i with
  | none => c.send w.1.1 t
  | some j => H.toRelayChannel.transmit c j w.1 t

theorem measurable_inputAt (t : Fin n) : Measurable (H.inputAt c t) := by
  apply Measurable.of_eval
  intro i
  have ht := (EuclideanSpace.proj t : Space n →L[ℝ] ℝ).measurable
  cases i with
  | none => exact ht.comp ((measurable_of_finite c.send).comp measurable_fst.fst)
  | some j => exact ht.comp ((H.toRelayChannel.measurable_transmit c j).comp measurable_fst)

theorem measurable_inputAt_uncurry :
    Measurable (fun p : Fin n × c.Sample => H.inputAt c p.1 p.2) :=
  measurable_from_prod_countable_right (H.measurable_inputAt c)

/-- Time sharing keeps the actual joint input distribution across transmitters. -/
def inputLaw [NeZero n] : Measure (Option ι → ℝ) :=
  ((Letters.Fano.uniform (Fin n)).prod c.law).map (fun p => H.inputAt c p.1 p.2)

instance inputLaw_probability [NeZero n] : IsProbabilityMeasure (H.inputLaw c) :=
  (Measure.isProbabilityMeasure_map_iff (H.measurable_inputAt_uncurry c).aemeasurable).mpr
    inferInstance

theorem inputLaw_integral [NeZero n] (f : (Option ι → ℝ) → ℝ) (hf : Measurable f)
    (hi : ∀ t, Integrable (fun w => f (H.inputAt c t w)) c.law) :
    Integrable f (H.inputLaw c) ∧
      (∫ x, f x ∂H.inputLaw c) = (∑ t, ∫ w, f (H.inputAt c t w) ∂c.law) / (n : ℝ) := by
  have hm := H.measurable_inputAt_uncurry c
  have hp : Integrable (fun p : Fin n × c.Sample => f (H.inputAt c p.1 p.2))
      ((Letters.Fano.uniform (Fin n)).prod c.law) :=
    (integrable_prod_iff (hf.comp hm).aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi, Integrable.of_finite⟩
  unfold inputLaw
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hp, ?_⟩
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_prod _ hp,
    Enum.uniform_integral_eq_sum, Fintype.card_fin]

private def inputBlock (w : c.Sample) (i : Option ι) : Space n :=
  match i with
  | none => c.send w.1.1
  | some j => H.toRelayChannel.transmit c j w.1

private theorem inputBlock_energy (hp : H.average c) (i : Option ι) :
    Integrable (fun w => ‖H.inputBlock c w i‖ ^ 2) c.law ∧
      (∫ w, ‖H.inputBlock c w i‖ ^ 2 ∂c.law) ≤ (n : ℝ) := by
  cases i with
  | none =>
    have hi : Integrable (fun a => ‖c.send a‖ ^ 2) (Letters.Fano.uniform c.M) :=
      Integrable.of_finite
    refine ⟨(hi.comp_fst _).comp_fst _, ?_⟩
    simp only [inputBlock, RelayCode.law]
    rw [integral_fun_fst (fun w : c.Base => ‖c.send w.1‖ ^ 2), probReal_univ, one_smul,
      RelayCode.baseLaw, integral_fun_fst (fun a : c.M => ‖c.send a‖ ^ 2),
      probReal_univ, one_smul]
    exact hp.1
  | some j =>
    refine ⟨(hp.2 j).1.comp_fst _, ?_⟩
    simp only [inputBlock, RelayCode.law]
    rw [integral_fun_fst (fun w : c.Base => ‖H.toRelayChannel.transmit c j w‖ ^ 2),
      probReal_univ, one_smul]
    exact (hp.2 j).2

theorem inputAt_integrable_sq (hp : H.average c) (t : Fin n) (i : Option ι) :
    Integrable (fun w => (H.inputAt c t w i) ^ 2) c.law := by
  refine (H.inputBlock_energy c hp i).1.mono'
    (((measurable_pi_apply i).comp (H.measurable_inputAt c t)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have h := PiLp.norm_apply_le (H.inputBlock c w i) t
  have he : H.inputAt c t w i = H.inputBlock c w i t := by cases i <;> rfl
  rw [Real.norm_of_nonneg (sq_nonneg _), he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The averaged joint input law has unit power at every transmitter. -/
theorem inputLaw_coordinate_admissible [NeZero n] (hp : H.average c) (i : Option ι) :
    MemLp (fun x : Option ι → ℝ => x i) 2 (H.inputLaw c) ∧
      (∫ x, (x i) ^ 2 ∂H.inputLaw c) ≤ 1 := by
  have hi := H.inputAt_integrable_sq c hp
  obtain ⟨hi', he⟩ := H.inputLaw_integral c (fun x => (x i) ^ 2)
    ((measurable_pi_apply i).pow_const 2) (fun t => hi t i)
  refine ⟨(memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr hi', ?_⟩
  rw [he, div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    one_mul, ← integral_finsetSum Finset.univ (fun t _ => hi t i)]
  calc
    (∫ w, ∑ t, (H.inputAt c t w i) ^ 2 ∂c.law) =
        ∫ w, ‖H.inputBlock c w i‖ ^ 2 ∂c.law := by
      congr 1
      funext w
      rw [EuclideanSpace.real_norm_sq_eq]
      cases i <;> rfl
    _ ≤ (n : ℝ) := (H.inputBlock_energy c hp i).2

end Networks.FullRelayChannel
