import Networks.NoisyCodeTrace

/-!
The block simulation and finite decoder are jointly measurable in any
ensemble with measurable book coordinates.
-/

noncomputable section

namespace Networks.NoisyCode

open Letters.Channel MeasureTheory

variable {ι : Type} {L : ι → ℕ} {b n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of the finite arrays as functions of the ensemble sample. -/
structure MeasurableBook (B : Ω → Book ι L b n m) : Prop where
  source : ∀ j a, Measurable (fun ω => (B ω).source j a)
  relay : ∀ j i k, Measurable (fun ω => (B ω).relay j i k)
  reproduction : ∀ j i k l, Measurable (fun ω => (B ω).reproduction j i k l)
  seed : ∀ j i k l, Measurable (fun ω => (B ω).seed j i k l)

namespace MeasurableBook

variable {B : Ω → Book ι L b n m} (hB : MeasurableBook B) (T : Rule ι b n)
include hB

theorem measurable_source (j : Fin (b + 1)) {a : Ω → Fin (m + 1)} (ha : Measurable a) :
    Measurable (fun ω => (B ω).source j (a ω)) :=
  Book.measurable_finite_section (hB.source j) ha measurable_id

theorem measurable_relay (j : Fin (b + 1)) (i : ι) {r : Ω → Label L i} (hr : Measurable r) :
    Measurable (fun ω => (B ω).relay j i (r ω)) :=
  Book.measurable_finite_section (hB.relay j i) hr measurable_id

theorem measurable_select (j : Fin (b + 1)) (i : ι) {r : Ω → Label L i}
    (hr : Measurable r) {y : Ω → Space n} (hy : Measurable y) :
    Measurable (fun ω => (B ω).select T j i (r ω) (y ω)) := by
  refine Book.measurable_finite_section (f := fun k ω => (B ω).select T j i k (y ω))
    (a := r) (z := id) ?_ hr measurable_id
  intro k
  apply Book.measurable_getD_firstAccepted
  intro l
  exact (T.measurable_mark j i).comp
    (((hB.relay j i k).prodMk (hy.prodMk (hB.reproduction j i k l))).prodMk (hB.seed j i k l))

variable [Fintype ι] (H : FullRelayChannel ι)

theorem measurable_obsBlock (j : Fin (b + 1)) (i : ι) {a : Ω → Fin (m + 1)}
    (ha : Measurable a) {r : Ω → Row L} (hr : Measurable r)
    {z : Ω → Noise ι n} (hz : Measurable z) :
    Measurable (fun ω => (B ω).obsBlock H (a ω) j (r ω) (z ω) i) :=
  (((hB.measurable_source j ha).const_smul (H.source i : ℝ)).add
    (Finset.measurable_fun_sum _ fun k _ => (hB.measurable_relay j k
      ((measurable_pi_apply k).comp hr)).const_smul (H.gain i k : ℝ))).add
      ((measurable_pi_apply i).comp hz.fst)

theorem measurable_sinkBlock (j : Fin (b + 1)) {a : Ω → Fin (m + 1)} (ha : Measurable a)
    {r : Ω → Row L} (hr : Measurable r) {z : Ω → Noise ι n} (hz : Measurable z) :
    Measurable (fun ω => (B ω).sinkBlock H (a ω) j (r ω) (z ω)) :=
  (((hB.measurable_source j ha).const_smul (H.direct : ℝ)).add
    (Finset.measurable_fun_sum _ fun i _ => (hB.measurable_relay j i
      ((measurable_pi_apply i).comp hr)).const_smul (H.sink i : ℝ))).add hz.snd

theorem measurable_next (j : Fin (b + 1)) {a : Ω → Fin (m + 1)} (ha : Measurable a)
    {r : Ω → Row L} (hr : Measurable r) {z : Ω → Noise ι n} (hz : Measurable z) :
    Measurable (fun ω => (B ω).next T H (a ω) j (r ω) (z ω)) :=
  Measurable.of_eval fun i => hB.measurable_select T j i ((measurable_pi_apply i).comp hr)
    (hB.measurable_obsBlock H j i ha hr hz)

theorem measurable_simState {w : Ω → BlockSample ι b n m} (hw : Measurable w)
    (k : ℕ) (hk : k ≤ b + 1) : Measurable (fun ω => (B ω).simState T H (w ω) k hk) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have he :
        (fun ω => (B ω).simState T H (w ω) (k + 1) hk) =
        (fun ω => (B ω).next T H (w ω).1 ⟨k, Nat.lt_of_succ_le hk⟩
          ((B ω).simState T H (w ω) k (Nat.le_of_succ_le hk))
          ((w ω).2 ⟨k, Nat.lt_of_succ_le hk⟩)) := by
      funext ω
      rw [Book.simState]
    rw [he]
    exact hB.measurable_next T H _ hw.fst (ih _) ((measurable_pi_apply _).comp hw.snd)

theorem measurable_simPath {w : Ω → BlockSample ι b n m} (hw : Measurable w) :
    Measurable (fun ω => (B ω).simPath T H (w ω)) :=
  Measurable.of_eval fun j => hB.measurable_simState T H hw (j.val + 1) j.isLt

theorem measurable_simReceive {w : Ω → BlockSample ι b n m} (hw : Measurable w) :
    Measurable (fun ω => (B ω).simReceive T H (w ω)) := by
  apply Measurable.of_eval
  intro j
  simp only [Book.simReceive, Book.previous_simPath]
  exact hB.measurable_sinkBlock H j hw.fst (hB.measurable_simState T H hw j.val j.isLt.le)
    ((measurable_pi_apply j).comp hw.snd)

omit [Fintype ι] in
theorem measurableSet_passes (a : Fin (m + 1)) (p : Path L b)
    {y : Ω → Fin (b + 1) → Space n} (hy : Measurable y) :
    MeasurableSet {ω | (B ω).passes T (y ω) a p} := by
  have he : {ω | (B ω).passes T (y ω) a p} =
      ⋂ j, {ω | (B ω).candidate (y ω) a p j ∈ T.pass j} := by
    ext ω
    simp [Book.passes]
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  have hcandidate : Measurable (fun ω => (B ω).candidate (y ω) a p j) :=
    (hB.source j a).prodMk ((Measurable.of_eval fun i => hB.relay j i (previous p j i)).prodMk
      ((Measurable.of_eval fun i => hB.reproduction j i (previous p j i) (p j i)).prodMk
        ((measurable_pi_apply j).comp hy)))
  exact hcandidate (T.measurable_pass j)

theorem measurableSet_qualifies (a : Fin (m + 1))
    {y : Ω → Fin (b + 1) → Space n} (hy : Measurable y) :
    MeasurableSet {ω | (B ω).qualifies T (y ω) a} := by
  have he : {ω | (B ω).qualifies T (y ω) a} =
      ⋃ p : Path L b, {ω | (B ω).passes T (y ω) a p} := by
    ext ω
    simp [Book.qualifies]
  rw [he]
  exact MeasurableSet.iUnion fun p => hB.measurableSet_passes T a p hy

theorem measurable_decodeBlocks {y : Ω → Fin (b + 1) → Space n} (hy : Measurable y) :
    Measurable (fun ω => (B ω).decodeBlocks T (y ω)) := by
  classical
  unfold Book.decodeBlocks
  apply Book.measurable_getD_firstAccepted
  intro a
  have he : (fun ω => decide ((B ω).qualifies T (y ω) a)) =
      (fun ω => if (B ω).qualifies T (y ω) a then true else false) := by
    funext ω
    by_cases h : (B ω).qualifies T (y ω) a <;> simp [h]
  rw [he]
  exact measurable_const.ite (hB.measurableSet_qualifies T a hy) measurable_const

/-- The error event can be integrated first over the physical noise and
then over the random book. -/
theorem measurableSet_simFailure {w : Ω → BlockSample ι b n m} (hw : Measurable w) :
    MeasurableSet {ω | (B ω).decodeBlocks T ((B ω).simReceive T H (w ω)) ≠ (w ω).1} :=
  (measurableSet_eq_fun
    (hB.measurable_decodeBlocks T (hB.measurable_simReceive T H hw)) hw.fst).compl

end MeasurableBook
end Networks.NoisyCode
