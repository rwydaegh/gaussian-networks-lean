import Networks.ExactObsRows
import Networks.ExactBridgeCuts
import Networks.RelayFresh

/-! The retained entrance labels are functions of the destination's upstream sample. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory RelayChannel Accounting
open Letters.Channel (Space)
open scoped Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

/-- The gate projection uses no noise from any destination receiver. -/
theorem gateAB_on_dest (w : c.Base) :
    project H G g c gatesAB (upstream c destUpstream w) = project H G g c gatesAB w := by
  have hsub : (gateUpstream : Set (Node k (Fin k))) ⊆ destUpstream := by
    intro j hj
    cases j <;> simp [gateUpstream, destUpstream, destBoundary, level] at hj ⊢
  have ho (v : Node k (Fin k)) (hv : v ∈ gateBoundary) (hu : v ∈ destUpstream) :=
    (N).observed_on_upstream c (gateCut H G g) v hv hsub hu w
  have hz (v : Node k (Fin k)) (hv : v ∈ destUpstream) :
      (upstream c destUpstream w).2 v = w.2 v := by simp [upstream, mask, hv]
  have hmem (o : Obs k k) : o ∈ gatesAB ↔
      (∃ t i, o = .a t i) ∨ ∃ t i, o = .b t i := by
    cases o <;> simp [gatesAB, Accounting.row, col, A, B]
  funext j
  obtain ⟨t, i, e⟩ | ⟨t, i, e⟩ := (hmem _).mp j.property
  · change observations H G g c (upstream c destUpstream w) j.val =
      observations H G g c w j.val
    rw [e]
    exact Prod.ext (ho (.A t i) rfl (by simp [destUpstream, destBoundary, level]))
      (Prod.ext (hz (.E t i) (by simp [destUpstream, destBoundary, level])) rfl)
  · change observations H G g c (upstream c destUpstream w) j.val =
      observations H G g c w j.val
    rw [e]
    exact Prod.ext (ho (.B t i) rfl (by simp [destUpstream, destBoundary, level]))
      (Prod.ext (hz (.H t i) (by simp [destUpstream, destBoundary, level]))
        (hz (.L t i) (by simp [destUpstream, destBoundary, level])))

/-- Both local transmissions can be computed from the retained gate labels. -/
theorem txHL_gate_factor (t i : Fin k) :
    ∃ f : (↥(gatesAB : Set (Obs k k)) → Label n) → Space n × Space n, Measurable f ∧
      (fun w => (tx (.H t i) w, tx (.L t i) w)) = f ∘ project H G g c gatesAB := by
  let S := A t i ∪ B t i
  have hs : S ⊆ gatesAB := by
    apply Set.union_subset
    · exact (Set.subset_iUnion (A t) i).trans ((Set.subset_iUnion Accounting.row t).trans Set.subset_union_left)
    · exact (Set.subset_iUnion (fun s => B s i) t).trans ((Set.subset_iUnion col i).trans Set.subset_union_right)
  let r : (↥(gatesAB : Set (Obs k k)) → Label n) → S → Label n := fun x j => x ⟨j, hs j.property⟩
  have hr : Measurable r := Measurable.of_eval fun j => measurable_pi_apply (⟨j, hs j.property⟩ : ↥(gatesAB : Set (Obs k k)))
  obtain ⟨f, hf, he⟩ := pair_processing H G g c t i
  exact ⟨f ∘ r, hf.comp hr, he⟩

end Networks.Exact.Phys
