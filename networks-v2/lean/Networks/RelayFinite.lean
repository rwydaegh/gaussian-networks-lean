import Networks.RelayFresh
import Networks.RelayPower

/-!
The joint law of all labels has finite total correlation. Insert labels
in increasing physical level. Once a label's receiver noise is removed,
every preceding label and the new noise-free signal are functions of
the remaining experiment. The Gaussian information bound is then finite.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Letters.ScoreTest
  RelayChannel Accounting
open scoped ENNReal Classical

variable {m k n : ℕ} (H : ScalarIC (Fin k)) (aux : Gains m (Fin k))
  (c : RelayCode (Node m (Fin k)) n)
local notation "N" => physical H aux
local notation "tx" => RelayChannel.transmit (physical H aux) c

private def receiver : Obs m k → Node m (Fin k)
  | .a a i => .A a i
  | .b a i => .B a i
  | .j => .J
  | .z => .Z
  | .v a i => .U a i
  | .d a i => .D a i
  | .l a i => .F a i

private theorem receiver_injective : Function.Injective (receiver (m := m) (k := k)) := by
  intro x y he
  cases x <;> cases y <;> simp [receiver] at he ⊢ <;> exact he

private def depth (o : Obs m k) := level (receiver o)

private theorem depth_le_two (o : Obs m k) : depth o ≤ 2 ↔ o ∈ gates ∪ Z := by
  cases o <;> simp [depth, receiver, level, gates, Accounting.side, J, col, B, Accounting.row, A, Z]

/-- Mask out just the fresh noise at one receiver, keeping all other
coordinates, including the independent source message. -/
private abbrev without (o : Obs m k) := upstream c {receiver o}ᶜ

private theorem tx_without (o : Obs m k) (v : Node m (Fin k)) (hv : level v < depth o)
    (w : c.Base) : tx v (without c o w) = tx v w := by
  let S := {u : Node m (Fin k) | level u < depth o}
  refine (N).transmit_congr c S ?_ (without c o w) w rfl ?_ v hv
  · intro i j hi he
    exact lt_trans ((N).acyclic i j he) hi
  · intro i hi
    have hne : i ≠ receiver o := by rintro rfl; exact lt_irrefl (depth o) hi
    simp [without, upstream, mask, hne]

private theorem noise_without (o : Obs m k) (v : Node m (Fin k)) (hv : level v < depth o)
    (w : c.Base) : (without c o w).2 v = w.2 v := by
  have hne : v ≠ receiver o := by rintro rfl; exact lt_irrefl (depth o) hv
  simp [without, upstream, mask, hne]

private theorem observed_without (o y : Obs m k) (hle : depth y ≤ depth o) (hne : y ≠ o)
    (w : c.Base) :
    (N).observed c (receiver y) (without c o w) = (N).observed c (receiver y) w := by
  have hno : receiver y ≠ receiver o := fun h => hne (receiver_injective h)
  have he : (without c o w).2 (receiver y) = w.2 (receiver y) := by
    simp [without, upstream, mask, hno]
  rw [RelayChannel.observed, RelayChannel.observed, he]
  refine congrArg (fun z : Space n => ((N).source (receiver y) : ℝ) • c.send w.1 +
    z + w.2 (receiver y)) ?_
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : (N).gain (receiver y) v = 0
  · simp [h]
  rw [tx_without H aux c o v (lt_of_lt_of_le ((N).acyclic _ _ h) hle)]

private theorem earlier_without (o y : Obs m k) (ho : 2 < depth o)
    (hle : depth y ≤ depth o) (hne : y ≠ o) (w : c.Base) :
    observations H aux c (without c o w) y = observations H aux c w y := by
  have he := observed_without H aux c o y hle hne w
  cases y with
  | a a i => exact Prod.ext he (noise_without c o (.E a i) ho w)
  | b a i => exact Prod.ext he (noise_without c o (.H a i) ho w)
  | j | z | d _ _ | l _ _ => exact Prod.ext he rfl
  | v a i =>
    have hno : Node.U a i ≠ receiver o := fun h =>
      hne (receiver_injective h)
    have hnoise : (without c o w).2 (.U a i) = w.2 (.U a i) := by
      simp [without, upstream, mask, hno]
    change (coreOut H aux c a i (without c o w), _) = (coreOut H aux c a i w, _)
    have ht (t : Fin k) := tx_without H aux c o (.E a t) ho w
    simp only [coreOut, ht, hnoise]

private def shift : Obs m k → c.Base → Space n
  | .v a i => fun w => H.signal (fun t => tx (.E a t) w) i
  | .d a i => coherentSignal (tx (.H a i)) (tx (.U a i))
  | .l a i => tx (.L a i)
  | _ => fun _ => 0

private theorem shift_eq (o : Obs m k) (ho : 2 < depth o) (w : c.Base) :
    observations H aux c w o = (shift H aux c o w + w.2 (receiver o), 0) := by
  cases o <;> simp [depth, receiver, level] at ho
  · rfl
  · simp [observations, physical, observed_F, receiver, shift]
  · simp [observations, physical, observed_D, receiver, shift, coherentSignal, halfSum]

private theorem shift_without (o : Obs m k) (ho : 2 < depth o) :
    shift H aux c o = shift H aux c o ∘ without c o := by
  funext w
  have he (v : Node m (Fin k)) (hv : level v < depth o) :=
    tx_without H aux c o v hv w
  cases o with
  | v a i =>
    have hv (t : Fin k) := he (.E a t) ho
    simp only [Function.comp_apply, shift, hv]
  | d a i =>
    have ht := he (.H a i) ho
    have hu := he (.U a i) (by simp [depth, receiver, level])
    simp only [Function.comp_apply, shift, coherentSignal, ht, hu]
  | l a i => exact (he (.L a i) ho).symm
  | _ => simp [depth, receiver, level] at ho

private theorem shift_L2 (hp : (N).average c) (o : Obs m k) :
    MemLp (shift H aux c o) 2 c.baseLaw := by
  have ht (v : Node m (Fin k)) : MemLp (tx v) 2 c.baseLaw :=
    (memLp_two_iff_integrable_sq_norm ((N).measurable_transmit c v).aestronglyMeasurable).mpr
      (hp.2 v).1
  cases o with
  | v a i =>
    exact memLp_finsetSum Finset.univ fun t _ => (ht (.E a t)).const_smul (H.gain i t : ℝ)
  | d a i => exact ((ht (.H a i)).add (ht (.U a i))).const_smul (1/2 : ℝ)
  | l a i => exact ht (.L a i)
  | _ => exact memLp_const _

private theorem shift_measurable (o : Obs m k) (ho : 2 < depth o) :
    Measurable (shift H aux c o) := by
  have he : shift H aux c o = fun w => (observations H aux c w o).1 - w.2 (receiver o) := by
    funext w
    rw [shift_eq H aux c o ho]
    exact (add_sub_cancel_right _ _).symm
  rw [he]
  exact ((measurable_pi_apply o).comp (measurable_observations H aux c)).fst.sub
    ((measurable_pi_apply _).comp measurable_snd)

private theorem fresh_info_finite (hp : (N).average c) (o : Obs m k) (ho : 2 < depth o) :
    info c.baseLaw (without c o) (fun w => observations H aux c w o) ≠ ∞ := by
  let z := fun w : c.Base => w.2 (receiver o)
  have hz : Measurable z := (measurable_pi_apply _).comp measurable_snd
  have hz' : c.baseLaw.map z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (receiver o)).comp measurePreserving_snd).map_eq
  have hi : IndepFun (without c o) z c.baseLaw := by
    have hd : Disjoint ({receiver o} : Set (Node m (Fin k)))ᶜ {receiver o} := disjoint_compl_left
    simpa [without, mask, z, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply (receiver o))
  have hs := shift_measurable H aux c o ho
  have hw := shift_without H aux c o ho
  have hind : IndepFun (fun w => (without c o w, shift H aux c o w)) z c.baseLaw := by
    have h := hi.comp (measurable_id.prodMk hs) measurable_id
    rw [hw]
    exact h
  have hi₂ := (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp (shift_L2 H aux c hp o)
  have hf := (info_gaussian (measurable_upstream c _) hs hz hs hz' hw hind hi₂).1
  have he : (fun w => observations H aux c w o) =
      (fun x : Space n => (x, (0 : Space n))) ∘ (fun w => shift H aux c o w + z w) :=
    funext (shift_eq H aux c o ho)
  rw [he]
  exact ne_top_of_le_ne_top hf (KL.info_map_le c.baseLaw (measurable_upstream c _)
    (hs.add hz) (measurable_id.prodMk measurable_const))

/-- For the first layer, conditional independence and the single-gate
Gaussian bounds suffice. For the other layers, the earlier labels are
functions of the experiment with the one new noise removed. -/
private theorem increment_finite (hn : 0 < n) (hp : (N).average c)
    (S : Set (Obs m k)) (o : Obs m k) (ho : o ∉ S) (hle : ∀ y ∈ S, depth y ≤ depth o) :
    info c.baseLaw (project H aux c S) (fun w => observations H aux c w o) ≠ ∞ := by
  let Y := fun w => observations H aux c w o
  have hy : Measurable Y := (measurable_pi_apply o).comp (measurable_observations H aux c)
  have hs := measurable_project H aux c S
  by_cases hd : depth o ≤ 2
  · have hg := (depth_le_two o).mp hd
    have hS : S ⊆ gates ∪ Z := fun x hx => (depth_le_two x).mp ((hle x hx).trans hd)
    have h := (gate_marginals H aux c hn hp o hg).1
    have he := gate_fresh H aux c S hS o hg ho
    refine ne_top_of_le_ne_top h ?_
    rw [← he, info_comm hs hy, info_comm (hs.prodMk (measurable_upstream c _)) hy]
    exact KL.info_map_le c.baseLaw hy (hs.prodMk (measurable_upstream c _)) measurable_fst
  · have ht := lt_of_not_ge hd
    have he : project H aux c S ∘ without c o = project H aux c S := by
      funext w y
      have hne : y.val ≠ o := fun h => ho (h ▸ y.property)
      exact earlier_without H aux c o y ht (hle y y.property) hne w
    refine ne_top_of_le_ne_top (fresh_info_finite H aux c hp o ht) ?_
    rw [info_comm hs hy, info_comm (measurable_upstream c _) hy, ← he]
    exact KL.info_map_le c.baseLaw hy (measurable_upstream c _) hs

private theorem finiteTC_finset (hn : 0 < n) (hp : (N).average c)
    (s : Finset (Obs m k)) : KL.tc (law H aux c) (↑s) ≠ ∞ := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.coe_empty, KL.tc_empty]
      exact ENNReal.zero_ne_top
    obtain ⟨o, ho, hle⟩ := Finset.exists_max_image s depth h
    have hrest := ih (s.erase o) (Finset.erase_ssubset ho)
    have hnmem : o ∉ (↑(s.erase o) : Set (Obs m k)) := by simp
    have hj : (↑s : Set (Obs m k)) = insert o (↑(s.erase o)) := by
      rw [← Finset.coe_insert, Finset.insert_erase ho]
    rw [hj, law, KL.tc_insert c.baseLaw (measurable_observations H aux c) hnmem]
    exact ENNReal.add_ne_top.mpr ⟨hrest, increment_finite H aux c hn hp _ o hnmem
      (fun y hy => hle y (Finset.mem_of_mem_erase hy))⟩

/-- Finiteness for the complete projected experiment, including the
common gate outputs and the dependent core and final observations. -/
theorem finiteTC (hn : 0 < n) (hp : (N).average c) :
    klDiv (law H aux c) (KL.product (law H aux c)) ≠ ∞ := by
  have h := finiteTC_finset H aux c hn hp Finset.univ
  rw [Finset.coe_univ] at h
  have he := KL.tc_reindex (law H aux c) id Function.injective_id
  change klDiv ((law H aux c).map id) (KL.product ((law H aux c).map id)) =
    KL.tc (law H aux c) (Set.range id) at he
  rw [Set.range_id, Measure.map_id] at he
  exact he ▸ h

end Networks.Parity
