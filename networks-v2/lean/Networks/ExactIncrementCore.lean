import Networks.ExactObs
import Networks.ExactAccounting
import Networks.ExactBoundaryTC
import Networks.ExactIncrementInfo
import Networks.RelayBridge

/-! The additional gate dependence from the fresh observation at J. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.Channel (Space)
open Letters.OutputDivergence (noise)
open Letters.ScoreTest
open Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

private theorem j_not_mem_gatesAB : (Obs.j : Obs k k) ∉ gatesAB := by
  simp [gatesAB, row, col, A, B]

private theorem gates_eq_insert : (gates : Set (Obs k k)) = insert .j gatesAB := by
  ext i
  simp [gates, side, J, gatesAB]
  tauto

private abbrev withoutJ := RelayChannel.upstream c ({Node.J} : Set (Node k (Fin k)))ᶜ

private theorem noise_withoutJ (v : Node k (Fin k)) (hv : v ≠ .J) (w : c.Base) :
    (withoutJ c w).2 v = w.2 v := by
  simp [withoutJ, RelayChannel.upstream, RelayChannel.mask, hv]

private theorem tx_withoutJ (v : Node k (Fin k)) (hv : level v < 3) (w : c.Base) :
    tx v (withoutJ c w) = tx v w := by
  let S := {u : Node k (Fin k) | level u < 3}
  refine (N).transmit_congr c S ?_ (withoutJ c w) w rfl ?_ v hv
  · intro i j hi he
    exact lt_trans ((N).acyclic i j he) hi
  · intro i hi
    exact noise_withoutJ c i (fun h => by subst i; exact (lt_irrefl 3) hi) w

private theorem observed_withoutJ (v : Node k (Fin k)) (hv : level v < 3) (w : c.Base) :
    (N).observed c v (withoutJ c w) = (N).observed c v w := by
  have hno : v ≠ .J := fun h => by subst v; exact (lt_irrefl 3) hv
  rw [RelayChannel.observed, RelayChannel.observed, noise_withoutJ c v hno]
  refine congrArg (fun z : Space n => ((N).source v : ℝ) • c.send w.1 + z + w.2 v) ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (N).gain v i = 0
  · simp [h]
  rw [tx_withoutJ H G g c i (lt_trans ((N).acyclic v i h) hv)]

private abbrev combinedAB := project H G g c (gatesAB : Set (Obs k k))

private theorem combinedAB_withoutJ (w : c.Base) :
    combinedAB H G g c (withoutJ c w) = combinedAB H G g c w := by
  funext i
  rcases i with ⟨i, hi⟩
  change observations H G g c (withoutJ c w) i = observations H G g c w i
  cases i with
  | a t j =>
    simp [observations, labels, observed_withoutJ H G g c (.A t j) (by simp [level] : level (.A t j) < 3),
      noise_withoutJ c (.E t j) (by simp)]
  | b t j =>
    simp [observations, observed_withoutJ H G g c (.B t j) (by simp [level] : level (.B t j) < 3),
      noise_withoutJ c (.H t j) (by simp), noise_withoutJ c (.L t j) (by simp)]
  | v _ _ | d _ _ | l _ _ | j | z =>
    simp [gatesAB, row, col, A, B] at hi

private def gatePair (w : c.Base) : Space n × Space n :=
  ((N).observed c .W w, w.2 .Y)

private theorem measurable_gatePair : Measurable (gatePair H G g c) :=
  ((N).measurable_observed c .W).prodMk ((measurable_pi_apply Node.Y).comp measurable_snd)

private def recoverY (z : Space n × Space n) : Space n :=
  c.relay .Y ((G.WtoY : ℝ) • c.relay .W z.1 + z.2)

private theorem measurable_recoverY : Measurable (recoverY G c) :=
  (c.measurable_relay .Y).comp
    ((((c.measurable_relay .W).comp measurable_fst).const_smul (G.WtoY : ℝ)).add measurable_snd)

private theorem recoverY_eq : recoverY G c ∘ gatePair H G g c = tx .Y := by
  funext w
  have hsum : (∑ i, ((N).gain .Y i : ℝ) • tx i w) = (G.WtoY : ℝ) • tx .W w := by
    rw [Finset.sum_eq_single Node.W]
    · rfl
    · intro i _ h
      cases i <;> simp_all [channel, gain]
    · simp
  rw [(N).transmit_eq c .Y, RelayChannel.observed,
    show (N).source .Y = 0 from rfl, Rat.cast_zero, zero_smul, zero_add, hsum,
    (N).transmit_eq c .W]
  rfl

private theorem gate_pair_info :
    info c.baseLaw (combinedAB H G g c) (fun w => gateObs H G g c w .j) =
      info c.baseLaw (combinedAB H G g c) (gatePair H G g c) := by
  have hA := measurable_project H G g c gatesAB
  have hW := measurable_gatePair H G g c
  have hJ := (measurable_pi_apply Obs.j).comp (measurable_gateObs H G g c)
  let pad : Space n × Space n → Label n := fun p => (p.1, p.2, 0)
  let unpad : Label n → Space n × Space n := fun p => (p.1, p.2.1)
  exact le_antisymm (KL.info_map_le c.baseLaw hA hW (f := pad) (by unfold pad; fun_prop))
    (KL.info_map_le c.baseLaw hA hJ (f := unpad) (by unfold unpad; fun_prop))

private theorem actual_gate_pair_info :
    info c.baseLaw (combinedAB H G g c) (fun w => observations H G g c w .j) =
      info c.baseLaw (combinedAB H G g c) (fun w => (gatePair H G g c w, residualJ H G g c w)) := by
  have hA := measurable_project H G g c gatesAB
  have hW := (measurable_gatePair H G g c).prodMk (measurable_residualJ H G g c)
  have hJ := (measurable_pi_apply Obs.j).comp (measurable_observations H G g c)
  let f : (Space n × Space n) × Space n → Label n := fun p => (p.1.1, p.1.2, p.2)
  let r : Label n → (Space n × Space n) × Space n := fun p => ((p.1, p.2.1), p.2.2)
  exact le_antisymm (KL.info_map_le c.baseLaw hA hW (f := f) (by unfold f; fun_prop))
    (KL.info_map_le c.baseLaw hA hJ (f := r) (by unfold r; fun_prop))

private theorem residualJ_indep :
    IndepFun (fun w => ((gatePair H G g c w, combinedAB H G g c w), scale (G.l : ℝ) (tx .X) w))
      (fun w => w.2 Node.J) c.baseLaw := by
  have hd : Disjoint ({Node.J} : Set (Node k (Fin k)))ᶜ {Node.J} := disjoint_compl_left
  have h := (RelayChannel.upstream_indep c hd).comp
    (((measurable_gatePair H G g c).prodMk (measurable_project H G g c gatesAB)).prodMk
      (((N).measurable_transmit c .X).const_smul (G.l : ℝ))) (measurable_pi_apply Node.J)
  have he (w : c.Base) : gatePair H G g c (withoutJ c w) = gatePair H G g c w := by
    unfold gatePair
    rw [observed_withoutJ H G g c .W (by simp [level] : level (Node.W : Node k (Fin k)) < 3),
      noise_withoutJ c .Y (by simp)]
  change IndepFun (fun w : c.Base => ((gatePair H G g c (withoutJ c w),
    combinedAB H G g c (withoutJ c w)), (G.l : ℝ) • tx .X (withoutJ c w)))
    (fun w => RelayChannel.mask {Node.J} w.2 Node.J) c.baseLaw at h
  simpa only [he, combinedAB_withoutJ H G g c, scale,
    tx_withoutJ H G g c .X (by simp [level] : level (Node.X : Node k (Fin k)) < 3),
    RelayChannel.mask, Set.mem_singleton, ite_true] using h

/-- Adding the residual at J preserves finiteness and raises the gate total
correlation by at most its noise-relative entropy conditional on Y. -/
theorem compare_gate_tc (hp : (N).average c)
    (hg : KL.tc (gateLaw H G g c) gates ≠ ∞) :
    KL.tc (law H G g c) gates ≠ ∞ ∧
      (KL.tc (law H G g c) gates).toReal - (KL.tc (gateLaw H G g c) gates).toReal ≤
        Letters.Smoothed.entropyGiven c.baseLaw (tx .Y) (scale (G.l : ℝ) (tx .X)) - noise n := by
  have hfull : KL.tc (law H G g c) gates =
      KL.tc (law H G g c) gatesAB +
        info c.baseLaw (combinedAB H G g c) (fun w => (gatePair H G g c w, residualJ H G g c w)) := by
    rw [gates_eq_insert, law, KL.tc_insert c.baseLaw (measurable_observations H G g c) j_not_mem_gatesAB,
      actual_gate_pair_info H G g c]
  have hgate : KL.tc (gateLaw H G g c) gates =
      KL.tc (law H G g c) gatesAB + info c.baseLaw (combinedAB H G g c) (gatePair H G g c) := by
    rw [gates_eq_insert, gateLaw, KL.tc_insert c.baseLaw (measurable_gateObs H G g c) j_not_mem_gatesAB]
    change KL.tc (gateLaw H G g c) gatesAB + info c.baseLaw (gateProject H G g c gatesAB) _ = _
    rw [gate_tc_eq_of_omitsJ H G g c j_not_mem_gatesAB,
      gateProject_eq_of_omitsJ H G g c j_not_mem_gatesAB, gate_pair_info H G g c]
  have hz : c.baseLaw.map (fun w => w.2 Node.J) = stdGaussian (Space n) :=
    ((measurePreserving_eval _ Node.J).comp measurePreserving_snd).map_eq
  have hfinite := hg
  rw [hgate, ENNReal.add_ne_top] at hfinite
  have hS : Measurable (scale (G.l : ℝ) (tx .X)) :=
    ((N).measurable_transmit c .X).const_smul (G.l : ℝ)
  have hZ : Measurable (fun w : c.Base => w.2 Node.J) :=
    (measurable_pi_apply Node.J).comp measurable_snd
  let : StandardBorelSpace (↥(gatesAB : Set (Obs k k)) → Label n) :=
    @StandardBorelSpace.pi_countable _ inferInstance (fun _ => Label n)
      (fun _ => inferInstance) (fun _ => inferInstance)
  have hres := noisy_append_info (measurable_project H G g c gatesAB) (measurable_gatePair H G g c)
    hS hZ (measurable_recoverY G c)
    hz (residualJ_indep H G g c) (scale_energy (G.l : ℝ) (hp.2 .X).1) hfinite.2
  rw [recoverY_eq H G g c] at hres
  change (info c.baseLaw (combinedAB H G g c)
    (fun w => (gatePair H G g c w, residualJ H G g c w)) ≠ ∞ ∧
      (info c.baseLaw (combinedAB H G g c)
        (fun w => (gatePair H G g c w, residualJ H G g c w))).toReal -
      (info c.baseLaw (combinedAB H G g c) (gatePair H G g c)).toReal ≤
        Letters.Smoothed.entropyGiven c.baseLaw (tx .Y) (scale (G.l : ℝ) (tx .X)) - noise n) at hres
  refine ⟨?_, ?_⟩
  · rw [hfull, ENNReal.add_ne_top]
    exact ⟨hfinite.1, hres.1⟩
  · rw [hfull, hgate, ENNReal.toReal_add hfinite.1 hres.1, ENNReal.toReal_add hfinite.1 hfinite.2]
    linarith only [hres.2]

end Networks.Exact.Phys
