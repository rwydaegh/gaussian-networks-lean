import Networks.NoisyPackingBook
import Networks.NoisyCodeTrace

/-! Addressed rows on the actual random code. The simulated path and
destination observation are unchanged by modifications to unread rows. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory NoisyCode NoisyPacking
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {n b m : ℕ}
    (H : FullRelayChannel ι) (T : Rule ι b n) (a : Fin (m+1))

def path (w : Sample L b n m) : NoisyCode.Path L b :=
  (book w).simPath T H (a, fun j => (w j).1)

def sink (w : Sample L b n m) : Fin (b+1) → Space n :=
  (book w).simReceive T H (a, fun j => (w j).1)

def observe (w : Raw ι n) (i : ι) : Space n :=
  (H.source i : ℝ) • w.2.1 + (∑ k, (H.gain i k : ℝ) • w.2.2 k) + w.1.1 i

def receive (w : Raw ι n) : Space n :=
  (H.direct : ℝ) • w.2.1 + (∑ i, (H.sink i : ℝ) • w.2.2 i) + w.1.2

def step (j : Fin (b+1)) (p : Raw ι n × Proposals L n) : Row L :=
  fun i => (NoisyCover.firstAccepted fun l =>
    T.mark j i ((p.1.2.2 i, observe H p.1 i, (p.2 i l).1), (p.2 i l).2)).getD 0

theorem path_eq (w : Sample L b n m) (j : Fin (b+1)) :
    path H T a w j = step H T j (readBlock a (previous (path H T a w) j) (w j)) :=
  (book w).simPath_eq_next T H (a, fun k => (w k).1) j

theorem sink_eq (w : Sample L b n m) (j : Fin (b+1)) :
    sink H T a w j = receive H (readBlock a (previous (path H T a w) j) (w j)).1 := rfl

theorem path_congr_sink {w v : Sample L b n m} {t : NoisyCode.Path L b} (hw : path H T a w = t)
    (h : ∀ j, readBlock a (previous t j) (w j) = readBlock a (previous t j) (v j)) :
    path H T a v = t ∧ sink H T a w = sink H T a v := by
  subst t
  have he : path H T a v = path H T a w := by
    funext j
    induction j using Fin.induction with
    | zero =>
      rw [path_eq H T a v, path_eq H T a w, h, previous_zero, previous_zero]
    | succ j ih =>
      rw [path_eq H T a v, path_eq H T a w, h, previous_succ, previous_succ, ih]
  refine ⟨he, ?_⟩
  funext j
  rw [sink_eq H T a w, sink_eq H T a v, h, he]

theorem measurable_observe (i : ι) :
    Measurable (fun w : Raw ι n => observe H w i) := by
  unfold observe
  fun_prop

theorem measurable_receive : Measurable (receive (n := n) H) := by
  unfold receive
  fun_prop

theorem measurable_step (j : Fin (b+1)) : Measurable (step (L := L) H T j) := by
  refine Measurable.of_eval fun i => ?_
  let f (u : Label L i → Bool) := (NoisyCover.firstAccepted u).getD (0 : Label L i)
  have hf : Measurable f := measurable_of_countable _
  refine hf.comp (Measurable.of_eval fun l => (T.measurable_mark j i).comp ?_)
  have ho := measurable_observe (n := n) H i
  exact (((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
    ((ho.comp measurable_fst).prodMk (measurable_fst.comp ((measurable_pi_apply l).comp
      ((measurable_pi_apply i).comp measurable_snd))))).prodMk
    (measurable_snd.comp ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_readBlock :
    Measurable (fun z : Row L × Block L n m => readBlock a z.1 z.2) := by
  refine measurable_from_prod_countable_right fun k => ?_
  dsimp only [readBlock]
  fun_prop

theorem measurable_path : Measurable (path (L := L) H T a) := by
  apply Measurable.of_eval
  intro j
  induction j using Fin.induction with
  | zero =>
    simp_rw [path_eq H T a _ 0, previous_zero]
    exact (measurable_step H T _).comp
      ((measurable_readBlock a).comp ((measurable_const (a := (fun _ => 0 : Row L))).prodMk (measurable_pi_apply (0 : Fin (b+1)))))
  | succ j ih =>
    simp_rw [path_eq H T a _ j.succ, previous_succ]
    exact (measurable_step H T _).comp
      ((measurable_readBlock a).comp (ih.prodMk (measurable_pi_apply j.succ)))

theorem measurable_address (j : Fin (b+1)) :
    Measurable (fun w : Sample L b n m => readBlock a (previous (path H T a w) j) (w j)) := by
  refine (measurable_readBlock a).comp (Measurable.prodMk ?_ (measurable_pi_apply j))
  cases j using Fin.cases with
  | zero => exact measurable_const
  | succ j =>
    exact (measurable_pi_apply j.castSucc).comp (measurable_path H T a)

set_option maxHeartbeats 600000 in
theorem measurable_sink : Measurable (sink (L := L) H T a) := by
  refine Measurable.of_eval fun j => ?_
  simp_rw [sink_eq H T a _ j]
  exact (measurable_receive (n := n) H).comp
    (measurable_fst.comp (measurable_address (L := L) H T a j))

end Networks.NoisyTrajectory
