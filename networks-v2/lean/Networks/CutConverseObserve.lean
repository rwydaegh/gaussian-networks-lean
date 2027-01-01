import Networks.CutIndex
import Networks.CutConverseFresh
import Networks.CutConverseHistory

/-! The receiving side of a cut sees each of its relays and the destination.
The strictly causal encoders on this side can be run on the observed prefix. -/

noncomputable section

namespace Networks.CutConverse

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (H : FullRelayChannel ι) (c : RelayCode ι n) (S : Finset ι)

abbrev Rows (S : Finset ι) := Fintype.card (CutIndex.Output S)

/-- Select precisely the receiving noises of the cut. -/
def rowIndex (S : Finset ι) : Fin (Rows S) ↪ Option ι where
  toFun i := ((Fintype.equivFin (CutIndex.Output S)).symm i).map Subtype.val
  inj' := by
    intro i j h
    apply (Fintype.equivFin (CutIndex.Output S)).symm.injective
    exact Option.map_injective Subtype.val_injective h

def word (w : c.Sample) : CutIndex.Output S → Space n
  | none => H.received c w
  | some j => H.toRelayChannel.observed c j.val w.1

def out (t : Fin n) (w : c.Sample) : Space (Rows S) :=
  WithLp.toLp 2 fun i => word H c S w ((Fintype.equivFin _).symm i) t

theorem out_apply (t : Fin n) (w : c.Sample) (i : CutIndex.Output S) :
    out H c S t w (Fintype.equivFin _ i) = word H c S w i t := by
  simp [out]

theorem measurable_out (t : Fin n) : Measurable (out H c S t) := by
  have hw (i : CutIndex.Output S) : Measurable (fun w => word H c S w i) := by
    cases i with
    | none => exact H.measurable_received c
    | some i => exact (H.toRelayChannel.measurable_observed c i.val).comp measurable_fst
  exact (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => (EuclideanSpace.proj t : Space n →L[ℝ] ℝ).measurable.comp
      (hw ((Fintype.equivFin _).symm i)))

def project (i : CutIndex.Output S) (p : Fin n → Space (Rows S)) : Space n :=
  WithLp.toLp 2 fun t => p t (Fintype.equivFin _ i)

theorem measurable_project (i : CutIndex.Output S) : Measurable (project (n := n) S i) :=
  (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun t =>
    (EuclideanSpace.proj (Fintype.equivFin _ i) : Space (Rows S) →L[ℝ] ℝ).measurable.comp
      (measurable_pi_apply t))

theorem received_info_le :
    info c.law (fun w => w.1.1) (H.received c) ≤
      info c.law (fun w => w.1.1) (fun w t => out H c S t w) := by
  have he : H.received c = project S none ∘ (fun w t => out H c S t w) := by
    funext w
    ext t
    exact (out_apply H c S t w none).symm
  rw [he]
  exact Accounting.KL.info_map_le c.law measurable_fst.fst
    (Measurable.of_eval (measurable_out H c S)) (measurable_project S none)

/-- Reconstruct the symbols sent by the relays outside the cut. -/
def replay (p : Fin n × (Fin n → Space (Rows S))) (i : {i // i ∉ S}) : ℝ :=
  c.relay i.val (project S (some i) p.2) p.1

theorem measurable_replay : Measurable (replay c S) := by
  apply measurable_from_prod_countable_right
  intro t
  exact Measurable.of_eval fun i =>
    (EuclideanSpace.proj t : Space n →L[ℝ] ℝ).measurable.comp
      ((c.measurable_relay i.val).comp (measurable_project S (some i)))

theorem replay_eq (t : Fin n) (w : c.Sample) (i : {i // i ∉ S}) :
    replay c S (t, past (out H c S) t w) i = H.toRelayChannel.transmit c i.val w.1 t := by
  rw [H.toRelayChannel.transmit_eq]
  apply c.strict
  intro s hs
  change past (out H c S) t w s (Fintype.equivFin _ (some i)) = _
  rw [past, ite_eq_left hs]
  exact out_apply H c S s w (some i)

end Networks.CutConverse
