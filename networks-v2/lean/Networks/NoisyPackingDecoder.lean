import Networks.NoisyPackingRefresh
import Networks.NoisyTrajectoryBook

/-! The noisy network decoder on independent random books.
Every competitor is tested across all blocks. For each fixed true path
the entries on its source-side cuts can be refreshed simultaneously. -/

noncomputable section

namespace Networks.NoisyPacking

open MeasureTheory NoisyCode NoisyTrajectory Letters.Channel
open scoped ENNReal Classical

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {n b m : ℕ}
    (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    (H : FullRelayChannel ι) (T : Rule ι b n) (a : Fin (m + 1))

/-- The false-alarm condition on a score integrates only against the
source-side input and proposal distributions. The competing destination
observation and the entries on the other side are arbitrary. -/
def Normalized (f : Finset ι → ScoreInput ι n → ℝ) : Prop :=
  ∀ S x, (∫⁻ v, ENNReal.ofReal (Real.exp (f S (splice S x v))) ∂freshLaw P Q) ≤ 1

/-- A threshold for every cut of each block, including the empty relay set. -/
def Tests (f : Finset ι → ScoreInput ι n → ℝ) (q : Finset ι → ℝ) : Prop :=
  ∀ j, ∀ x ∈ T.pass j, ∀ S, (n : ℝ) * q S ≤ f S x

def acceptedPath (d : Fin (m + 1)) (u : NoisyCode.Path L b) : Set (Sample L b n m) :=
  {w | (book w).passes T (sink H T a w) d u}

theorem measurableSet_acceptedPath (d : Fin (m + 1)) (u : NoisyCode.Path L b) :
    MeasurableSet (acceptedPath H T a d u) := by
  unfold acceptedPath Book.passes
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have h : Measurable (fun w : Sample L b n m => (book w).candidate (sink H T a w) d u j) := by
    have hs := measurable_sink (L := L) H T a
    unfold book Book.candidate toBook
    fun_prop
  exact h (T.measurable_pass j)

variable {P Q H T a}
    {f : Finset ι → ScoreInput ι n → ℝ} {q : Finset ι → ℝ}

/-- The true trajectory has probability as a prefactor. No uniformity
assumption about the compression labels is required. -/
theorem one_path (H : FullRelayChannel ι) (T : Rule ι b n)
    (hf : ∀ S, Measurable (f S)) (hn : Normalized P Q f) (ht : Tests T f q)
    {a d : Fin (m + 1)} (hd : d ≠ a) (t u : NoisyCode.Path L b) :
    sampleLaw L b m P Q ({w | path H T a w = t} ∩ acceptedPath H T a d u) ≤
      ENNReal.ofReal (Real.exp (-NoisyPath.threshold q n t d u)) *
        sampleLaw L b m P Q {w | path H T a w = t} := by
  let S := NoisyPath.previousSupport t u
  let c (w : Sample L b n m) (j : Fin (b + 1)) :=
    (book w).candidate (sink H T a w) d u j
  let z (w : Sample L b n m) (j : Fin (b + 1)) (v : Block L n m) :=
    f (S j) (splice (S j) (c w j) (readFresh d (previous u j) (u j) v))
  have hz (w : Sample L b n m) (j : Fin (b + 1)) : Measurable (z w j) :=
    ((hf _).comp (measurable_splice _ _)).comp
      (measurePreserving_readFresh P Q d (previous u j) (u j)).measurable
  have ha (w v : Sample L b n m) (hw : path H T a (replace a t w v) = t) :
      path H T a w = t ∧ sink H T a (replace a t w v) = sink H T a w :=
    path_congr_sink H T a hw fun _ => readBlock_replaceBlock _ _ _ _
  refine packing_of_refresh (g := replace a t) (measurePreserving_replace P Q a t)
    ((measurable_path H T a) (measurableSet_singleton t))
    (measurableSet_acceptedPath H T a d u) (fun w v hw => (ha w v hw).1)
    (fun w v => ∑ j, z w j (v j)) _ ?_ ?_ ?_
  · exact fun w _ => Finset.measurable_fun_sum _ fun j _ =>
      (hz w j).comp (measurable_pi_apply j)
  · intro w _
    refine sum_score_normalized (fun _ => blockLaw L m P Q) (z w) (hz w) fun j => ?_
    have hp := measurePreserving_readFresh P Q d (previous u j) (u j)
    exact (hp.lintegral_comp (((hf (S j)).comp (measurable_splice (S j) (c w j))).exp.ennreal_ofReal)).le.trans
      (hn (S j) (c w j))
  · intro w v hw hv
    refine Finset.sum_le_sum fun j _ => ?_
    have h := ht j _ (hv j) (S j)
    rw [(ha w v hw).2, candidate_replace a d hd t u w v] at h
    exact h

/-- The probability that any wrong message passes with any compression
path. The finite estimate includes the full terminal-label penalty. -/
theorem wrong_message [DecidableEq ι] (H : FullRelayChannel ι) (T : Rule ι b n)
    (a : Fin (m + 1)) (hf : ∀ S, Measurable (f S))
    (hn : Normalized P Q f) (ht : Tests T f q)
    (r : ι → ℝ) (R δ : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ S, R + δ + ∑ i ∈ S, r i ≤ q S)
    (hL : ∀ i, (L i : ℝ) + 1 ≤ Real.exp ((n : ℝ) * r i))
    (hM : (m : ℝ) + 1 ≤ Real.exp ((n : ℝ) * ((b : ℝ) + 1) * R)) :
    sampleLaw L b m P Q {w | ∃ d ≠ a, (book w).qualifies T (sink H T a w) d} ≤
      ENNReal.ofReal (NoisyPath.bound r δ b n) := by
  let E (t : NoisyCode.Path L b) := {w : Sample L b n m | path H T a w = t}
  have hm (t : NoisyCode.Path L b) : MeasurableSet (E t) :=
    (measurable_path H T a) (measurableSet_singleton t)
  have hd : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ ht hu => h (ht.symm.trans hu)
  have h := packing_union (μ := sampleLaw L b m P Q)
    E (acceptedPath H T a) a (NoisyPath.threshold q n) (NoisyPath.bound r δ b n)
    hm hd (fun t _ u hne => one_path H T hf hn ht hne t u)
    (fun t => NoisyPath.sum_exp_le q n t r R δ hr hq
      (fun i => by simpa [Label] using hL i) (by simpa using hM))
  apply le_trans (measure_mono ?_) h
  rintro w ⟨d, hne, u, hu⟩
  exact ⟨Set.mem_iUnion.mpr ⟨path H T a w, rfl⟩, d, u, hne, hu⟩

end Networks.NoisyPacking
