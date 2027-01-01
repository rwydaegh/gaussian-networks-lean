import Networks.EnumNoise
import Networks.IdealError

/-!
For independent interference-channel messages, the joint error is the
uniform average of the conditional errors.  Each receiver's long white
noise vector can be formed by concatenating its independent blocks.
-/

noncomputable section

namespace Networks.ICSumCoding

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

private theorem uniform_average {M Ω : Type} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {E : Set (M × Ω)} (hE : MeasurableSet E) :
    ((Fano.uniform M).prod ν).real E =
      (∑ x : M, ν.real {z | (x, z) ∈ E}) / (Fintype.card M : ℝ) := by
  rw [measureReal_def, Measure.prod_apply hE, Fano.uniform, lintegral_smul_measure,
    smul_eq_mul, lintegral_count, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    div_eq_mul_inv, mul_comm]
  rfl

/-- Average first over all independent noise blocks and then over the
independent uniform message tuple. -/
theorem jointError_blocks {ι : Type} [Fintype ι] [DecidableEq ι] {n B : ℕ}
    (H : ScalarIC ι) (v : ι → User (B*n)) :
    H.jointError v =
      (∑ x : ScalarIC.Messages v,
        (Measure.pi (fun _ : Fin B => Measure.pi (fun _ : ι => stdGaussian (Space n)))).real
          {z | ∃ i, (v i).decode (H.signal (fun j => (v j).X (x j)) i +
            packBlock (fun b => z b i)) ≠ x i}) /
      (Fintype.card (ScalarIC.Messages v) : ℝ) := by
  let ν := Measure.pi (fun _ : Fin B => Measure.pi (fun _ : ι => stdGaussian (Space n)))
  let join (w : Fin B → ι → Space n) (i : ι) := packBlock (fun b => w b i)
  have hj : MeasurePreserving join ν
      (Measure.pi (fun _ : ι => stdGaussian (Space (B*n)))) :=
    (measurePreserving_pi (fun _ : ι => Measure.pi (fun _ : Fin B => stdGaussian (Space n)))
      (fun _ => stdGaussian (Space (B*n))) (f := fun _ => packBlock)
      (fun _ => measurePreserving_packBlock)).comp
        (Enum.measurePreserving_transpose (Fin B) ι (stdGaussian (Space n)))
  let E := {w : ScalarIC.Sample v | ∃ i, (v i).decode (H.received v i w) ≠ w.1 i}
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun
      ((v i).measurable_decode.comp (H.measurable_received v i))
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hp := (MeasurePreserving.id (ScalarIC.messages v)).prod hj
  change ((ScalarIC.messages v).prod _).real E = _
  rw [← hp.measureReal_preimage hE.nullMeasurableSet, ScalarIC.messages,
    ← uniform_pi_finite (fun i => (v i).M)]
  exact uniform_average (hp.measurable hE)

end Networks.ICSumCoding
