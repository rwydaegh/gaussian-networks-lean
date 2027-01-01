import Networks.IdealError
import Letters.PackingLLN

/-!
For uniformly sampled outer words, the probability of exceeding any of
finitely many average costs vanishes. Each cost only needs a finite first
moment. The probability in the conclusion is the average, over words, of
the conditional probability over independent noise blocks.
-/

noncomputable section

namespace Networks.EnumLLN

open MeasureTheory Filter
open scoped Topology ENNReal

variable {M Ω ι : Type*} [Fintype M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace Ω] [Fintype ι]
    {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Split the independent pairs into a uniform word and its independent noise. -/
theorem split (B : ℕ) {E : Set ((Fin B → M) × (Fin B → Ω))} (hE : MeasurableSet E) :
    (Measure.pi (fun _ : Fin B => (Letters.Fano.uniform M).prod ν)).real
      {x | ((fun b => (x b).1), (fun b => (x b).2)) ∈ E} =
    (∑ w : Fin B → M, (Measure.pi (fun _ : Fin B => ν)).real {z | (w, z) ∈ E}) /
      (Fintype.card (Fin B → M) : ℝ) := by
  have hp := measurePreserving_arrowProdEquivProdArrow M Ω (Fin B)
    (fun _ => Letters.Fano.uniform M) (fun _ => ν)
  change (Measure.pi _).real (MeasurableEquiv.arrowProdEquivProdArrow M Ω (Fin B) ⁻¹' E) = _
  rw [← map_measureReal_apply hp.measurable hE, hp.map_eq,
    ← uniform_pi_finite (fun _ : Fin B => M), measureReal_def, Measure.prod_apply hE,
    Letters.Fano.uniform, lintegral_smul_measure, smul_eq_mul, lintegral_count,
    tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), div_eq_mul_inv, mul_comm]
  rfl

private theorem upperJoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : ι → X → ℝ} {r : ι → ℝ} (hm : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) μ) (hr : ∀ i, (∫ x, g i x ∂μ) < r i) :
    Tendsto (fun B : ℕ => (Measure.pi (fun _ : Fin B => μ)).real
      {x | ∃ i, r i * (B : ℝ) < ∑ b, g i (x b)}) atTop (𝓝 0) := by
  let P (B : ℕ) := Measure.pi (fun _ : Fin B => μ)
  let A (B : ℕ) (i : ι) := {x : Fin B → X | (B : ℝ) * r i < ∑ b, g i (x b)}
  have ht : Tendsto (fun B => ∑ i, (P B).real (A B i)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => Letters.PackingLLN.upper (hm i) (hi i) (hr i))
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun B => ?_) ht
  change (P B).real _ ≤ _
  rw [Set.ofPred_exists]
  simp_rw [mul_comm _ (B : ℝ)]
  exact measureReal_iUnion_fintype_le (μ := P B) (A B)

/-- Each component can test its own mean against its own strict threshold. -/
theorem upper {g : ι → M × Ω → ℝ} {r : ι → ℝ}
    (hm : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) ((Letters.Fano.uniform M).prod ν))
    (hr : ∀ i, (∫ x, g i x ∂(Letters.Fano.uniform M).prod ν) < r i) :
    Tendsto (fun B : ℕ =>
      (∑ w : Fin B → M, (Measure.pi (fun _ : Fin B => ν)).real
        {z | ∃ i, r i * (B : ℝ) < ∑ b, g i (w b, z b)}) /
        (Fintype.card (Fin B → M) : ℝ)) atTop (𝓝 0) := by
  refine (upperJoint hm hi hr).congr' (Eventually.of_forall fun B => ?_)
  let E := {p : (Fin B → M) × (Fin B → Ω) |
    ∃ i, r i * (B : ℝ) < ∑ b, g i (p.1 b, p.2 b)}
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun b _ => (hm i).comp
        (((measurable_pi_apply b).comp measurable_fst).prodMk
          ((measurable_pi_apply b).comp measurable_snd)))
  exact split (ν := ν) B hE

end Networks.EnumLLN
