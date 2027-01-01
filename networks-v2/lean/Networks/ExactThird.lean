import Networks.ExactThirdChain
import Networks.ExactTerminal
import Networks.ExactBoundaryGate

/-! The third cut for the actual relay transmissions. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory RelayChannel Letters.Channel Letters.ScoreTest Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c
local notation "RH" => fun t i => scale (G.dg : ℝ) (tx (Node.H t i))
local notation "RU" => fun t i => scale (G.dg : ℝ) (tx (Node.U t i))
local notation "branch" => output c.baseLaw (scale (g : ℝ) (tx Node.rootBranch))

private theorem sum_D_cells (q : Node k (Fin k) → ℝ) :
    (∑ o, ∑ t : Fin k, ∑ i : Fin k, if o = .D t i then q o else 0) =
      ∑ t, ∑ i, q (.D t i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  simp

private theorem third_cost_sum :
    (∑ v, if v ∈ destBoundary then thirdCost H G g c v else 0) =
      (∑ t, ∑ i, coherentLeftGain c.baseLaw ((RH) t i) ((RU) t i)) +
        output c.baseLaw (mix G.l G.mu (tx .X) (tx .Y)) + branch := by
  let q := thirdCost H G g c
  have he (v : Node k (Fin k)) : (if v ∈ destBoundary then q v else 0) =
      (∑ t : Fin k, ∑ i : Fin k, if v = .D t i then q v else 0) +
      (if v = .Z then q v else 0) + (if v = .branch then q v else 0) := by
    cases v <;> simp [mem_destBoundary, q, thirdCost, eq_comm, ite_and]
  change (∑ v, if v ∈ destBoundary then q v else 0) = _
  simp only [he, Finset.sum_add_distrib, sum_D_cells, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- After revealing A and B, the bypass costs zero, each coherent receiver
costs its left-conditioned entropy, and only Z and the branch remain. -/
theorem third_bound (hn : 0 < (n : ℝ)) (hp : (N).average c) (hf : FiniteTC H G g c) :
    let P := KL.profile (law H G g c) (marginal H G g c) hn hf
    (N).messageInfo c / (n : ℝ) ≤ P.H gatesAB +
      (∑ t, ∑ i, coherentLeftGain c.baseLaw ((RH) t i) ((RU) t i)) + P.H Z + branch := by
  obtain ⟨hgate, hH⟩ := gateAB_info H G g c hn hp hf
  have h := third_with_coordinates H G g c hn (thirdCost H G g c) hgate
    (fun v hv => third_coordinate H G g c hn hp hv)
  rw [hH, third_cost_sum H G g c] at h
  dsimp only
  rw [Z, KL.profile_singleton]
  simpa only [marginal, add_assoc] using h

end Networks.Exact.Phys

#print axioms Networks.Exact.Phys.third_bound
