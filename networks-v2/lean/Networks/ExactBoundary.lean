import Networks.ExactBoundaryGate

/-! Entrance and destination inequalities for the exact relay channel. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory RelayChannel Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c
local notation "R" => RelayChannel.messageInfo (channel H G g) c / (n : ℝ)
local notation "branch" => output c.baseLaw (scale (g : ℝ) (tx Node.rootBranch))
local notation "P[" hn "," hf "]" => KL.profile (law H G g c) (marginal H G g c) hn hf

private theorem gateIndices_eq :
    (gateIndices : Set (Option (Obs k k))) = insert none (some '' gates) := by
  ext i
  cases i <;> simp [gateIndices]

private theorem destIndices_eq :
    (destIndices : Set (Option (Obs k k))) = insert none (some '' (dest ∪ Z)) := by
  ext i
  cases i <;> simp [destIndices]

private theorem sum_marginal_cells (f : Fin k → Fin k → Obs k k) (q : Obs k k → ℝ) :
    (∑ o, ∑ t, ∑ i, if o = f t i then q o else 0) = ∑ t, ∑ i, q (f t i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  simp

private theorem gate_marginal_sum (q : Obs k k → ℝ) :
    Profile.marginalSum q gates =
      (∑ t, ∑ i, q (.a t i)) + (∑ t, ∑ i, q (.b t i)) + q .j := by
  have he (o : Obs k k) : (if o ∈ gates then q o else 0) =
      (∑ t, ∑ i, if o = .a t i then q o else 0) +
      (∑ t, ∑ i, if o = .b t i then q o else 0) +
      (if o = .j then q o else 0) := by
    cases o <;> simp [gates, Accounting.side, Accounting.row, col, A, B, J, eq_comm, ite_and]
  unfold Profile.marginalSum
  simp only [he, Finset.sum_add_distrib, sum_marginal_cells, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Every expected-power code obeys the entrance inequality, including
the possible branch, with the J coordinate truncated to W and the Y noise. -/
theorem entrance_bound (hn : 0 < (n : ℝ)) (hp : (N).average c) (hf : FiniteTC H G g c) :
    R ≤ (∑ t, ∑ i, (P[hn, hf]).H (A t i)) + (∑ t, ∑ i, (P[hn, hf]).H (B t i)) +
      output c.baseLaw (scale (G.b : ℝ) (tx .rootW)) -
      KL.rate (gateLaw H G g c) n gates + branch := by
  have hmarg : ∀ i ∈ gateIndices,
      let I := info c.baseLaw (upstream c gateUpstream) (fun w => gateLabels H G g c w i)
      I ≠ ∞ ∧ I.toReal / n = i.elim branch (gateMarginal H G g c) := by
    intro i hi
    cases i with
    | none => exact branch_marginal H G g c hp (gateCut H G g) rfl
    | some i => exact gate_marginal H G g c hp i hi
  have h := branch_cut_bound c.baseLaw (measurable_upstream c gateUpstream)
    (measurable_gateLabels H G g c) gates
    (by simpa only [← gateIndices_eq] using gate_fresh H G g c)
    (gateMarginal H G g c) branch n hn (by simpa only [← gateIndices_eq] using hmarg)
  rw [← gateIndices_eq] at h
  have hmsg := div_le_div_of_nonneg_right (gate_message H G g c h.1) hn.le
  refine hmsg.trans (h.2.trans_eq ?_)
  change Profile.marginalSum (gateMarginal H G g c) gates + branch -
    KL.rate (gateLaw H G g c) n gates = _
  rw [gate_marginal_sum]
  simp only [A, B, KL.profile_singleton, gateMarginal]
  ring

/-- The destination inequality uses the full physical profile on D, L,
and Z, with the possible branch charged separately. -/
theorem destination_bound (hn : 0 < (n : ℝ)) (hp : (N).average c) (hf : FiniteTC H G g c) :
    R ≤ (P[hn, hf]).H (dest ∪ Z) + branch := by
  have hmarg : ∀ i ∈ destIndices,
      let I := info c.baseLaw (upstream c destUpstream) (fun w => destLabels H G g c w i)
      I ≠ ∞ ∧ I.toReal / n = i.elim branch (marginal H G g c) := by
    intro i hi
    cases i with
    | none => exact branch_marginal H G g c hp (destCut H G g) (by simp [destBoundary])
    | some i => exact dest_marginal H G g c hp i hi
  have h := branch_cut_bound c.baseLaw (measurable_upstream c destUpstream)
    (measurable_destLabels H G g c) (dest ∪ Z)
    (by simpa only [← destIndices_eq] using dest_fresh H G g c)
    (marginal H G g c) branch n hn (by simpa only [← destIndices_eq] using hmarg)
  rw [← destIndices_eq] at h
  have hmsg := div_le_div_of_nonneg_right (dest_message H G g c h.1) hn.le
  refine hmsg.trans (h.2.trans_eq ?_)
  change Profile.marginalSum (marginal H G g c) (dest ∪ Z) + branch -
    KL.rate (law H G g c) n (dest ∪ Z) = _
  rw [KL.profile_H]
  ring

end Networks.Exact.Phys
