import Networks.IdealError

/-!
Marginal success probabilities for scalar interference channels. A sum of
marginal failure probabilities gives an upper bound on joint error with a
fixed factor loss. These quantities and the energy of each sender are
invariant under bijective relabeling of the finite message alphabets.
-/

noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Uniform mean energy in scalar coordinates, before the unit-power test. -/
theorem energy_eq {d : ℕ} (a : User d) :
    (∫ m, ‖a.X m‖ ^ 2 ∂Fano.uniform a.M) =
      (∑ m : a.M, ∑ t : Fin d, (a.X m t) ^ 2) / (Fintype.card a.M : ℝ) := by
  rw [Fano.uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [Space, EuclideanSpace.real_norm_sq_eq]

theorem energy_lt_iff {d : ℕ} (a : User d) :
    (∫ m, ‖a.X m‖ ^ 2 ∂Fano.uniform a.M) < d ↔
      (∑ m : a.M, ∑ t : Fin d, (a.X m t) ^ 2) < (d : ℝ) * Fintype.card a.M := by
  rw [energy_eq, div_lt_iff₀ (by exact_mod_cast Fintype.card_pos (α := a.M))]

variable {ι : Type} [Fintype ι] {n : ℕ} (H : ScalarIC ι) (u : ι → User n)

/-- Marginal probability of correct decoding at receiver `i`. -/
def success (i : ι) : ℝ :=
  (ScalarIC.law u).real {w | (u i).decode (H.received u i w) = w.1 i}

private theorem measurable_success (i : ι) :
    MeasurableSet {w | (u i).decode (H.received u i w) = w.1 i} :=
  measurableSet_eq_fun ((u i).measurable_decode.comp (H.measurable_received u i))
    ((measurable_pi_apply i).comp measurable_fst)

/-- Condition on the independent uniform messages and retain only the noise
of receiver `i`. Each summand is a probability under standard Gaussian noise. -/
theorem success_eq [DecidableEq ι] (i : ι) :
    success H u i =
      (∑ m : ScalarIC.Messages u, (stdGaussian (Space n)).real
        {z | (u i).decode (H.signal (fun j => (u j).X (m j)) i + z) = m i}) /
      ∏ j, (Fintype.card (u j).M : ℝ) := by
  let E : Set (ScalarIC.Messages u × Space n) :=
    {w | (u i).decode (H.signal (fun j => (u j).X (w.1 j)) i + w.2) = w.1 i}
  have hE : MeasurableSet E := by
    have hs : Measurable (fun m : ScalarIC.Messages u =>
        H.signal (fun j => (u j).X (m j)) i) := measurable_of_finite _
    exact measurableSet_eq_fun
      ((u i).measurable_decode.comp ((hs.comp measurable_fst).add measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst)
  let f := fun w : ScalarIC.Sample u => (w.1, w.2 i)
  have hp : MeasurePreserving f (ScalarIC.law u)
      ((ScalarIC.messages u).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval _ i)
  change (ScalarIC.law u).real (f ⁻¹' E) = _
  rw [hp.measureReal_preimage hE.nullMeasurableSet, ScalarIC.messages,
    ← uniform_pi_finite (fun j => (u j).M), measureReal_def, Measure.prod_apply hE,
    Fano.uniform, lintegral_smul_measure, smul_eq_mul, lintegral_count,
    tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Fintype.card_pi,
    Nat.cast_prod, div_eq_mul_inv, mul_comm]
  rfl

/-- The factor on the right is fixed as the block length grows. -/
theorem failure_bounds :
    H.jointError u ≤ ∑ i, (1 - success H u i) ∧
      (∑ i, (1 - success H u i)) ≤ Fintype.card ι * H.jointError u := by
  let bad (i : ι) := {w : ScalarIC.Sample u | (u i).decode (H.received u i w) ≠ w.1 i}
  have hf (i : ι) : 1 - success H u i = (ScalarIC.law u).real (bad i) := by
    rw [← probReal_univ (μ := ScalarIC.law u), success,
      ← measureReal_compl (measurable_success H u i)]
    rfl
  simp_rw [hf]
  constructor
  · rw [ScalarIC.jointError, Set.ofPred_exists]
    exact measureReal_iUnion_fintype_le bad
  · have h (i : ι) : (ScalarIC.law u).real (bad i) ≤ H.jointError u :=
      measureReal_mono (fun _ hw => ⟨i, hw⟩)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

variable (v : ι → User n) (e : ∀ i, (u i).M ≃ (v i).M)

private def rename (w : ScalarIC.Sample u) : ScalarIC.Sample v :=
  (fun i => e i (w.1 i), w.2)

private theorem rename_law :
    MeasurePreserving (rename u v e) (ScalarIC.law u) (ScalarIC.law v) := by
  have hp : MeasurePreserving (fun m : ScalarIC.Messages u => fun i => e i (m i))
      (ScalarIC.messages u) (ScalarIC.messages v) :=
    measurePreserving_pi (fun i => Fano.uniform (u i).M) (fun i => Fano.uniform (v i).M)
      (f := fun i => e i) (fun i => measurePreserving_uniform_equiv (e i))
  exact hp.prod (MeasurePreserving.id _)

variable (hx : ∀ i m, (v i).X (e i m) = (u i).X m)
  (hd : ∀ i x, (v i).decode x = e i ((u i).decode x))

omit [Fintype ι] in
include hx in
theorem energy_relabel (i : ι) :
    (∫ m, ‖(v i).X m‖^2 ∂Fano.uniform (v i).M) =
      (∫ m, ‖(u i).X m‖^2 ∂Fano.uniform (u i).M) := by
  have hp := measurePreserving_uniform_equiv (e i)
  rw [← hp.map_eq, integral_map hp.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simp only [hx]

include hx hd in
private theorem correct_rename (w : ScalarIC.Sample u) (i : ι) :
    (v i).decode (H.received v i (rename u v e w)) = (rename u v e w).1 i ↔
      (u i).decode (H.received u i w) = w.1 i := by
  simp only [hd, ScalarIC.received, rename, hx, Equiv.apply_eq_iff_eq]

include hx hd in
theorem success_relabel (i : ι) : success H v i = success H u i := by
  unfold success
  rw [← (rename_law u v e).measureReal_preimage (measurable_success H v i).nullMeasurableSet]
  congr 1
  ext w
  exact correct_rename H u v e hx hd w i

include hx hd in
theorem jointError_relabel : H.jointError v = H.jointError u := by
  have hm : MeasurableSet {w | ∃ i, (v i).decode (H.received v i w) ≠ w.1 i} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => (measurable_success H v i).compl
  unfold ScalarIC.jointError
  rw [← (rename_law u v e).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext w
  exact exists_congr fun i => not_congr (correct_rename H u v e hx hd w i)

end Networks.ICSum
