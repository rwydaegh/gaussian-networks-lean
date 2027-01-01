import Networks.NoisyCodeRates
import Networks.NoisyPackingDecoder
import Networks.NoisyPathDerandomize
import Networks.NoisyRateMargin
import Networks.NoisyTrajectoryLaw

/-! From the true-path and packing estimates to a deterministic nominal relay code. -/

noncomputable section

namespace Networks.NoisyOperational

open MeasureTheory NoisyCode NoisyPacking NoisyTrajectory Letters.Channel
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ι → ℕ} {n b m : ℕ}

/-- The true path fails if it misses a decoder test or an input word is too long. -/
def trueBad (H : FullRelayChannel ι) (T : Rule ι b n) (a : Fin (m + 1)) :
    Set (Sample L b n m) :=
  {w | ¬ ∀ j, trueInput H T a w j ∈ T.pass j ∧ NoisyPath.powerOK b (trueInput H T a w j)}

omit [DecidableEq ι] in
private theorem measurableSet_trueBad (H : FullRelayChannel ι) (T : Rule ι b n)
    (a : Fin (m + 1)) (h : Measurable (trueInput (L := L) H T a)) :
    MeasurableSet (trueBad (L := L) H T a) := by
  unfold trueBad
  rw [← Set.compl_ofPred]
  apply MeasurableSet.compl
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  rw [Set.ofPred_and]
  have he := (measurable_pi_apply j).comp h
  exact (he (T.measurable_pass j)).inter (he (NoisyPath.measurableSet_powerOK b))

private def wrongBad (H : FullRelayChannel ι) (T : Rule ι b n) (a : Fin (m + 1)) :
    Set (Sample L b n m) :=
  {w | ∃ d ≠ a, (book w).qualifies T (sink H T a w) d}

omit [DecidableEq ι] in
private theorem measurableSet_wrongBad (H : FullRelayChannel ι) (T : Rule ι b n)
    (a : Fin (m + 1)) : MeasurableSet (wrongBad (L := L) H T a) := by
  have he : wrongBad (L := L) H T a =
      ⋃ d : {d : Fin (m + 1) // d ≠ a}, ⋃ p : NoisyCode.Path L b,
        acceptedPath H T a d.val p := by
    ext w
    simp only [wrongBad, Set.mem_ofPred_eq, Set.mem_iUnion, acceptedPath, Book.qualifies,
      Subtype.exists, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun p =>
    measurableSet_acceptedPath H T a d.val p

/-- Combine an upper bound on the true-path failure probability with the
wrong-message estimate, and then fix the codebooks and acceptance seeds. -/
theorem nominal_of_true_bound (H : FullRelayChannel ι) (T : Rule ι b n)
    (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    {f : Finset ι → ScoreInput ι n → ℝ} {q : Finset ι → ℝ}
    (hf : ∀ S, Measurable (f S)) (hn : Normalized P Q f) (ht : Tests T f q)
    (r : ι → ℝ) (R δ : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ S, R + δ + ∑ i ∈ S, r i ≤ q S)
    (hL : ∀ i, (L i : ℝ) + 1 ≤ Real.exp ((n : ℝ) * r i))
    (hM : (m : ℝ) + 1 ≤ Real.exp ((n : ℝ) * ((b : ℝ) + 1) * R))
    (hm : ∀ a : Fin (m + 1), Measurable (trueInput (L := L) H T a))
    (E : ℝ) (hE : 0 ≤ E)
    (hbound : ∀ a, sampleLaw L b m P Q (trueBad H T a) ≤ ENNReal.ofReal E) :
    ∃ B : Book ι L b n m,
      NoisyPath.risk (B.code T) H (((b+2)*n : ℕ) : ℝ) ≤ E + NoisyPath.bound r δ b n := by
  let riskSet (a : Fin (m + 1)) := trueBad (L := L) H T a ∪ wrongBad H T a
  refine NoisyPath.exists_book H T P Q riskSet
    (fun a => (measurableSet_trueBad H T a (hm a)).union (measurableSet_wrongBad H T a))
    _ (add_nonneg hE (NoisyPath.bound_nonneg r δ b n)) ?_ ?_
  · intro a
    rw [ENNReal.ofReal_add hE (NoisyPath.bound_nonneg r δ b n)]
    exact (measure_union_le _ _).trans
      (add_le_add (hbound a) (wrong_message H T a hf hn ht r R δ hr hq hL hM))
  · intro a w hw
    have htrue : w ∉ trueBad (L := L) H T a := fun h => hw (Or.inl h)
    have hwrong : w ∉ wrongBad (L := L) H T a := fun h => hw (Or.inr h)
    have hb : ∀ j, trueInput (L := L) H T a w j ∈ T.pass j ∧
        NoisyPath.powerOK b (trueInput (L := L) H T a w j) := by
      simpa only [trueBad, Set.mem_ofPred_eq, not_not] using htrue
    exact ⟨fun j => (hb j).1, fun j => (hb j).2,
      fun a' hne hh => hwrong ⟨a', hne, hh⟩⟩

end Networks.NoisyOperational
