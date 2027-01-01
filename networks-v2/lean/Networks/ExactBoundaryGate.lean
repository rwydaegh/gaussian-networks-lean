import Networks.ExactAccounting
import Networks.ExactBoundaryAbstract
import Networks.ExactBoundaryRates
import Networks.ExactBridge

/-! Gate total correlation and the A/B information used in the third cut. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory RelayChannel Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g

/-- Finite expected power makes the total correlation of the entrance
observations finite, with no hypothesis on the remaining observations. -/
theorem gate_tc_finite (hp : (N).average c) :
    KL.tc (gateLaw H G g c) (gates : Set (Obs k k)) ≠ ∞ :=
  (finite_cut_identity c.baseLaw (measurable_upstream c gateUpstream)
    (measurable_gateObs H G g c) gates (gateCore_fresh H G g c)
    (gateMarginal H G g c) n (gate_marginal H G g c hp)).2.1

theorem gatesAB_subset_gates : (gatesAB : Set (Obs k k)) ⊆ gates := by
  intro i hi
  simp only [gatesAB, gates, Accounting.side, Set.mem_union] at hi ⊢
  tauto

theorem j_not_mem_gatesAB : Obs.j ∉ (gatesAB : Set (Obs k k)) := by
  simp [gatesAB, Accounting.row, col, A, B]

/-- Joint A/B information from the first layer is the A/B profile entropy. -/
theorem gateAB_info (hn : 0 < (n : ℝ)) (hp : (N).average c) (hf : FiniteTC H G g c) :
    let I := info c.baseLaw (upstream c gateUpstream) (project H G g c gatesAB)
    I ≠ ∞ ∧ I.toReal / n = (KL.profile (law H G g c) (marginal H G g c) hn hf).H gatesAB := by
  have hmarg (i : Obs k k) (hi : i ∈ gatesAB) :
      let I := info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w i)
      I ≠ ∞ ∧ I.toReal / n = marginal H G g c i := by
    have h := gate_marginal H G g c hp i (gatesAB_subset_gates hi)
    cases i <;> try exact h
    exact (j_not_mem_gatesAB hi).elim
  have h := KL.cut_bound c.baseLaw (measurable_upstream c gateUpstream)
    (measurable_gateObs H G g c) gatesAB
    (fun S hs i hi his => gateCore_fresh H G g c S (hs.trans gatesAB_subset_gates)
      i (gatesAB_subset_gates hi) his)
    (marginal H G g c) hn (gate_finiteTC H G g c hf) hmarg
  change _ ∧ _ = (KL.profile (gateLaw H G g c) (marginal H G g c) hn
    (gate_finiteTC H G g c hf)).H gatesAB at h
  change (info c.baseLaw (upstream c gateUpstream) (gateProject H G g c gatesAB)) ≠ ∞ ∧
    (info c.baseLaw (upstream c gateUpstream) (gateProject H G g c gatesAB)).toReal / n = _ at h
  rw [gateProject_eq_of_omitsJ H G g c j_not_mem_gatesAB, KL.profile_H, KL.rate,
    gate_tc_eq_of_omitsJ H G g c j_not_mem_gatesAB] at h
  simpa only [KL.profile_H, KL.rate] using h

end Networks.Exact.Phys
