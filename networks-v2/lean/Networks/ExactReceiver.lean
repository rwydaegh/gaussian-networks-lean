import Networks.ExactLowerComplete
import Networks.ExactBoundary
import Networks.ExactIncrement
import Networks.ExactFinite
import Networks.ExactThird
import Networks.RangeExact

/-!
The one-packet receiver construction and the converse use exactly the
same channel. The price bound enters only after the finite-code observation
profile has been built. All auxiliary gains are fixed before the backoff,
the error target and the block length.
-/

noncomputable section
namespace Networks.Exact
open Accounting

variable {k n : ℕ} {T C₀ K : ℝ}

namespace Phys

/-- An arbitrary expected-power code supplies the complete physical
profile, including the gate information when W is withheld. -/
theorem observation_facts (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
    (hUnit : ∀ i, H.power i = 1) (c : RelayCode (Node k (Fin k)) n)
    (hn : 0 < n) (hp : (channel H G g).average c) :
    ∃ (P : Profile (Obs k k)) (T₁ : ℝ), ObservationFacts H G g c P T₁ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hf := finiteTC H G g c hp
  let q := marginal H G g c
  refine ⟨KL.profile (law H G g c) q hn' hf, KL.rate (gateLaw H G g c) n gates,
    entrance_bound H G g c hn' hp hf, observation_increment H G g c hn' hp hf,
    third_bound H G g c hn' hp hf, destination_bound H G g c hn' hp hf,
    ?_, ?_, ?_, ?_, ?_, cell_data H G g c q hn' hf, row_markov H G g c q hn' hf,
    fun t => ⟨row_witness H G g c q hn' hf hUnit hp t⟩⟩
  · intro t i
    rw [Accounting.A, KL.profile_singleton]
    rfl
  · intro t i
    rw [Accounting.B, KL.profile_singleton]
    rfl
  · intro t i
    rw [Accounting.L, KL.profile_singleton]
    rfl
  · intro t i
    rw [Accounting.D, KL.profile_singleton]
    rfl
  · rw [Accounting.Z, KL.profile_singleton]
    rfl

end Phys

/-- A positive rational branch may carry independent fresh data. The
calibrated split and the gain choice do not require computable core rates. -/
theorem receiver_proofs (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ) (hg : 0 < g) (hUnit : ∀ i, H.power i = 1)
    (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) : ReceiverProofs A H r g := by
  obtain ⟨δ, hδ, hLower⟩ := exists_lower_complete A H r g hg hrT hC
  exact ⟨δ, hδ, fun G hG hm hdig =>
    ⟨hLower G hG hm hdig, fun _ hn c hp => Phys.observation_facts H G g hUnit c hn hp⟩⟩

/-- The operational relay hypotheses of the fixed-support range reduction
hold for every number of core users. -/
theorem relay_inputs (k : ℕ) : Range.RelayInputs k := by
  intro T C₀ K A H r g _ hg _ hUnit _ hrT hC _
  exact receiver_proofs A H r g hg.1 hUnit hrT hC

end Networks.Exact

#print axioms Networks.Exact.Phys.observation_facts
#print axioms Networks.Exact.receiver_proofs
#print axioms Networks.Exact.relay_inputs
