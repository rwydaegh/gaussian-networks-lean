import Networks.ExactObs
import Networks.AccountingCut
import Networks.GapLocal
import Networks.RelayPower

/-!
Extend finite gate total correlation to the complete observed law. Insert
the Z reading, then the core readings, then the final D and L readings.
Each added observation has its own Gaussian noise, independent of the
preceding observations and of its signal.
-/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
  RelayChannel Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

private def receiver : Obs k k → Node k (Fin k)
  | .a t i => .A t i
  | .b t i => .B t i
  | .j => .J
  | .z => .Z
  | .v t i => .U t i
  | .d t i => .D t i
  | .l t i => .Lout t i

private theorem receiver_injective : Function.Injective (receiver (k := k)) := by
  intro x y he
  cases x <;> cases y <;> simp [receiver] at he ⊢ <;> exact he

private def depth (o : Obs k k) := Exact.level (receiver o)

private def rank : Obs k k → ℕ
  | .a .. | .b .. | .j => 0
  | .z => 3
  | .v .. => 4
  | .d .. | .l .. => 5

private theorem rank_zero (o : Obs k k) : rank o = 0 ↔ o ∈ gates := by
  cases o <;> simp [rank, gates, side, J, col, B, Accounting.row, A]

private theorem rank_depth (o : Obs k k) (ho : 0 < rank o) :
    3 ≤ rank o ∧ depth o = rank o := by
  cases o <;> simp [rank, depth, receiver, Exact.level] at *

private theorem depth_le_rank (y : Obs k k) : depth y ≤ max 3 (rank y) := by
  cases y <;> norm_num [depth, receiver, Exact.level, rank]

/-- Keep the source message and every noise except that at the new receiver. -/
private abbrev without (o : Obs k k) := upstream c {receiver o}ᶜ

private theorem noise_without (o : Obs k k) (v : Node k (Fin k)) (hne : v ≠ receiver o)
    (w : c.Base) : (without c o w).2 v = w.2 v := by
  simp [without, upstream, mask, hne]

private theorem tx_without (o : Obs k k) (v : Node k (Fin k)) (hv : Exact.level v < depth o)
    (w : c.Base) : tx v (without c o w) = tx v w := by
  let S := {u : Node k (Fin k) | Exact.level u < depth o}
  refine (N).transmit_congr c S ?_ (without c o w) w rfl ?_ v hv
  · intro i j hi he
    exact lt_trans ((N).acyclic i j he) hi
  · intro i hi
    have hne : i ≠ receiver o := by rintro rfl; exact lt_irrefl (depth o) hi
    exact noise_without c o i hne w

private theorem observed_without (o : Obs k k) (v : Node k (Fin k))
    (hle : Exact.level v ≤ depth o) (hne : v ≠ receiver o) (w : c.Base) :
    (N).observed c v (without c o w) = (N).observed c v w := by
  rw [RelayChannel.observed, RelayChannel.observed, noise_without c o v hne w]
  refine congrArg (fun z : Space n => ((N).source v : ℝ) • c.send w.1 + z + w.2 v) ?_
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (N).gain v u = 0
  · simp [h]
  rw [tx_without H G g c o u (lt_of_lt_of_le ((N).acyclic _ _ h) hle)]

private theorem earlier_without (o y : Obs k k) (ho : 0 < rank o)
    (hle : rank y ≤ rank o) (hne : y ≠ o) (w : c.Base) :
    observations H G g c (without c o w) y = observations H G g c w y := by
  obtain ⟨h3, hdepth⟩ := rank_depth o ho
  have hlo : 2 < depth o := by omega
  have hdy : depth y ≤ depth o := by
    rw [hdepth]
    exact (depth_le_rank y).trans (max_le h3 hle)
  have hn : receiver y ≠ receiver o := fun h => hne (receiver_injective h)
  have he := observed_without H G g c o (receiver y) hdy hn w
  have hnoise (v : Node k (Fin k)) (hv : Exact.level v < depth o) :
      (without c o w).2 v = w.2 v := by
    refine noise_without c o v ?_ w
    intro h
    rw [h] at hv
    exact lt_irrefl (depth o) hv
  cases y with
  | a t i =>
    exact Prod.ext he (Prod.ext (hnoise (.E t i) hlo) rfl)
  | b t i =>
    exact Prod.ext he (Prod.ext (hnoise (.H t i) hlo) (hnoise (.L t i) hlo))
  | d t i | l t i | z => exact Prod.ext he rfl
  | j =>
    have hw : Exact.level (Node.W : Node k (Fin k)) < depth o := by
      change 1 < depth o
      omega
    have hneW : Node.W ≠ receiver o := by
      intro h
      rw [h] at hw
      exact lt_irrefl (depth o) hw
    have hW := observed_without H G g c o .W hw.le hneW w
    have hY := hnoise .Y hlo
    have hJ := noise_without c o .J hn w
    have hX := tx_without H G g c o .X hlo w
    simp only [observations, residualJ, scale, hW, hY, hJ, hX]
  | v t i =>
    have hU := noise_without c o (.U t i) hn w
    have hE (j : Fin k) := tx_without H G g c o (.E t j) hlo w
    simp only [observations, coreOut, hU, hE]

private def shift (o : Obs k k) (w : c.Base) : Space n :=
  match o with
  | .v t i => H.signal (fun j => tx (.E t j) w) i
  | _ => ∑ v, ((N).gain (receiver o) v : ℝ) • tx v w

private theorem shift_eq (o : Obs k k) (ho : 0 < rank o) (w : c.Base) :
    observations H G g c w o = (shift H G g c o w + w.2 (receiver o), 0, 0) := by
  cases o <;> simp [rank] at ho
  · rfl
  all_goals simp [observations, shift, receiver, RelayChannel.observed, channel, sourceGain]

private theorem shift_without (o : Obs k k) (ho : 0 < rank o) :
    shift H G g c o = shift H G g c o ∘ without c o := by
  funext w
  have hlo : 2 < depth o := by
    obtain ⟨h3, hd⟩ := rank_depth o ho
    omega
  have hs : (∑ v, ((N).gain (receiver o) v : ℝ) • tx v w) =
      ∑ v, ((N).gain (receiver o) v : ℝ) • tx v (without c o w) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : (N).gain (receiver o) v = 0
    · simp [h]
    rw [tx_without H G g c o v ((N).acyclic _ _ h) w]
  cases o with
  | v t i =>
    have hE (j : Fin k) := tx_without H G g c (.v t i) (.E t j) hlo w
    simp only [Function.comp_apply, shift, hE]
  | d _ _ | l _ _ | z => exact hs
  | _ => simp [rank] at ho

private theorem shift_L2 (hp : (N).average c) (o : Obs k k) :
    MemLp (shift H G g c o) 2 c.baseLaw := by
  have ht (v : Node k (Fin k)) : MemLp (tx v) 2 c.baseLaw :=
    (memLp_two_iff_integrable_sq_norm ((N).measurable_transmit c v).aestronglyMeasurable).mpr
      (hp.2 v).1
  have hs : MemLp (fun w => ∑ v, ((N).gain (receiver o) v : ℝ) • tx v w) 2 c.baseLaw :=
    memLp_finsetSum Finset.univ fun v _ => (ht v).const_smul ((N).gain (receiver o) v : ℝ)
  cases o with
  | v t i =>
    exact memLp_finsetSum Finset.univ fun j _ => (ht (.E t j)).const_smul (H.gain i j : ℝ)
  | _ => exact hs

private theorem shift_measurable (o : Obs k k) (ho : 0 < rank o) :
    Measurable (shift H G g c o) := by
  have he : shift H G g c o = fun w => (observations H G g c w o).1 - w.2 (receiver o) := by
    funext w
    rw [shift_eq H G g c o ho]
    exact (add_sub_cancel_right _ _).symm
  rw [he]
  exact ((measurable_pi_apply o).comp (measurable_observations H G g c)).fst.sub
    ((measurable_pi_apply _).comp measurable_snd)

private theorem fresh_info_finite (hp : (N).average c) (o : Obs k k) (ho : 0 < rank o) :
    info c.baseLaw (without c o) (fun w => observations H G g c w o) ≠ ∞ := by
  let z := fun w : c.Base => w.2 (receiver o)
  have hz : Measurable z := (measurable_pi_apply _).comp measurable_snd
  have hz' : c.baseLaw.map z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (receiver o)).comp measurePreserving_snd).map_eq
  have hi : IndepFun (without c o) z c.baseLaw := by
    have hd : Disjoint ({receiver o} : Set (Node k (Fin k)))ᶜ {receiver o} := disjoint_compl_left
    simpa [without, mask, z, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply (receiver o))
  have hs := shift_measurable H G g c o ho
  have hw := shift_without H G g c o ho
  have hind : IndepFun (fun w => (without c o w, shift H G g c o w)) z c.baseLaw := by
    have h := hi.comp (measurable_id.prodMk hs) measurable_id
    rw [hw]
    exact h
  have hi₂ := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp (shift_L2 H G g c hp o)
  have hf := (Parity.info_gaussian (measurable_upstream c _) hs hz hs hz' hw hind hi₂).1
  have he : (fun w => observations H G g c w o) =
      (fun x : Space n => (x, (0 : Space n), (0 : Space n))) ∘
        (fun w => shift H G g c o w + z w) :=
    funext (shift_eq H G g c o ho)
  rw [he]
  exact ne_top_of_le_ne_top hf (KL.info_map_le c.baseLaw (measurable_upstream c _)
    (hs.add hz) (measurable_id.prodMk (measurable_const.prodMk measurable_const)))

private theorem increment_finite (hp : (N).average c) (S : Set (Obs k k)) (o : Obs k k)
    (ho : o ∉ S) (hr : 0 < rank o) (hle : ∀ y ∈ S, rank y ≤ rank o) :
    info c.baseLaw (project H G g c S) (fun w => observations H G g c w o) ≠ ∞ := by
  let Y := fun w => observations H G g c w o
  have hy : Measurable Y := (measurable_pi_apply o).comp (measurable_observations H G g c)
  have hs := measurable_project H G g c S
  have he : project H G g c S ∘ without c o = project H G g c S := by
    funext w y
    have hne : y.val ≠ o := fun h => ho (h ▸ y.property)
    exact earlier_without H G g c o y hr (hle y y.property) hne w
  refine ne_top_of_le_ne_top (fresh_info_finite H G g c hp o hr) ?_
  rw [info_comm hs hy, info_comm (measurable_upstream c _) hy, ← he]
  exact KL.info_map_le c.baseLaw hy (measurable_upstream c _) hs

private theorem finiteTC_finset (hp : (N).average c) (hg : KL.tc (law H G g c) gates ≠ ∞)
    (s : Finset (Obs k k)) : KL.tc (law H G g c) (↑s) ≠ ∞ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.coe_empty, KL.tc_empty]
      exact ENNReal.zero_ne_top
    obtain ⟨o, ho, hle⟩ := Finset.exists_max_image s rank h
    by_cases hz : rank o = 0
    · refine ne_top_of_le_ne_top hg (GapLocal.tc_mono _ ?_)
      intro y hy
      exact (rank_zero y).mp (Nat.le_zero.mp ((hle y hy).trans_eq hz))
    have hrest := ih (s.erase o) (Finset.erase_ssubset ho)
    have hnmem : o ∉ (↑(s.erase o) : Set (Obs k k)) := by simp
    have hj : (↑s : Set (Obs k k)) = insert o (↑(s.erase o)) := by
      rw [← Finset.coe_insert, Finset.insert_erase ho]
    rw [hj, law, KL.tc_insert c.baseLaw (measurable_observations H G g c) hnmem]
    exact ENNReal.add_ne_top.mpr ⟨hrest, increment_finite H G g c hp _ o hnmem
      (Nat.pos_of_ne_zero hz) (fun y hy => hle y (Finset.mem_of_mem_erase hy))⟩

/-- Finite total correlation on the A, B and grouped common gates gives
finite total correlation for the whole experiment. -/
theorem finiteTC_of_gates (hp : (N).average c) (hg : KL.tc (law H G g c) gates ≠ ∞) :
    FiniteTC H G g c := by
  change ScalarIC.totalCorrelation (law H G g c) ≠ ∞
  rw [← GapLocal.tc_univ]
  simpa only [Finset.coe_univ] using finiteTC_finset H G g c hp hg Finset.univ

end Networks.Exact.Phys
