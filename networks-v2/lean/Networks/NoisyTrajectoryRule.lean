import Networks.NoisyTrajectoryTests
import Networks.NoisyOperational

/-! The decoder checks all cuts. The separate energy checks control the
probability of a subsequent modification to meet the power budget. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory NoisyCode NoisyPacking NoisyCover NoisyOperational Filter
open scoped ENNReal NNReal Classical Topology

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {m : ℕ} (H : FullRelayChannel ι)
    (b n : ℕ) (v : ι → ℝ≥0) (t r : ι → ℝ)
    (f : Finset ι → ScalarInput ι → ℝ) (hf : ∀ S, Measurable (f S)) (q : Finset ι → ℝ)

def clip (n : ℕ) (t : ι → ℝ) (i : ι) := ENNReal.ofReal (Real.exp ((n : ℝ) * t i))

def rule (hf : ∀ S, Measurable (f S)) (q : Finset ι → ℝ) : Rule ι b n where
  mark := rejectionMark (density := fun _ => density v n) (fun _ => clip n t)
  measurable_mark := measurable_rejectionMark (fun _ => measurable_density v n) _
  pass := fun _ => {x | ∀ S, (n : ℝ) * q S ≤ blockScore f S x}
  measurable_pass := fun _ => measurableSet_pass f q hf n

theorem measurable_rule_input (a : Fin (m+1)) :
    Measurable (trueInput (L := L) H (rule b n v t f hf q) a) :=
  measurable_trueInput (c := clip n t) H _ a (measurable_density v n) (fun _ _ => rfl)

theorem rule_tests : Tests (rule b n v t f hf q) (blockScore f) q :=
  fun _ _ h => h

def rawError (n : ℕ) : ℝ≥0∞ :=
  (↑(b+1 : ℕ) : ℝ≥0∞) * gaussianTarget H n (badBlock f q b n) +
  (↑(b+1 : ℕ) : ℝ≥0∞) * gaussianError H v (clip n t) (fun i => labelMax n (r i)) n

def error (n : ℕ) : ℝ := (min (rawError H b v t r f q n) 1).toReal

theorem error_nonneg : 0 ≤ error H b v t r f q n := ENNReal.toReal_nonneg

omit [Fintype ι] in
theorem clip_ge_one (ht : ∀ i, 0 ≤ t i) (i : ι) : 1 ≤ clip n t i := by
  unfold clip
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (ht i)))

theorem trueBad_le (hv : ∀ i, v i ≠ 0) (ht : ∀ i, 0 ≤ t i) (a : Fin (m+1)) :
    sampleLaw (fun i => labelMax n (r i)) b m (standard n) (proposal v n)
      (trueBad H (rule b n v t f hf q) a) ≤ ENNReal.ofReal (error H b v t r f q n) := by
  rw [error, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
  refine le_min ?_ prob_le_one
  let A := ⋃ j : Fin (b+1), (fun z : Fin (b+1) → ScoreInput ι n => z j) ⁻¹' badBlock f q b n
  have hm := measurableSet_badBlock f q hf b n
  have hA : MeasurableSet A := MeasurableSet.iUnion fun j => measurable_pi_apply j hm
  let T := rule b n v t f hf q
  have he : trueBad (L := fun i => labelMax n (r i)) H T a = trueInput H T a ⁻¹' A := by
    ext w
    simp only [trueBad, Set.mem_ofPred, A, Set.mem_preimage, Set.mem_iUnion, badBlock, T,
      rule, not_forall]
  rw [show rule b n v t f hf q = T by rfl, he]
  refine (gaussian_le H T a hv (clip_ge_one n t ht) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ _ => rfl) hA).trans (add_le_add ?_ le_rfl)
  unfold A
  refine (measure_iUnion_le _).trans_eq ?_
  rw [tsum_fintype]
  simp only [fun j => (measurePreserving_eval (fun _ : Fin (b+1) => gaussianTarget H n) j).measure_preimage
    hm.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Networks.NoisyTrajectory
