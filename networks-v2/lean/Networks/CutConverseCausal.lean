import Networks.CutConverseFresh
import Networks.CutConversePower
import Networks.FullRelayModel

/-! Strict causality propagates through the network at every channel use. -/

noncomputable section

namespace Networks.FullRelayChannel

open Letters.Channel CutConverse

variable {ι : Type} [Fintype ι] {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- All inputs at a use are determined by the message and strictly earlier noises. -/
theorem inputAt_congr (t : Fin n) (w w' : c.Sample) (hm : w.1.1 = w'.1.1)
    (hz : ∀ i s, s < t → noise c w i s = noise c w' i s) :
    H.inputAt c t w = H.inputAt c t w' := by
  induction t using WellFounded.induction (measure (fun u : Fin n => u.val)).wf with
  | h t ih =>
    funext i
    cases i with
    | none => simp only [inputAt, hm]
    | some j =>
      simp only [inputAt, RelayChannel.transmit_eq]
      apply c.strict
      intro s hs
      have he := ih s hs (fun i r hr => hz i r (lt_trans hr hs))
      let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj s
      have htx (k : ι) : p (H.toRelayChannel.transmit c k w.1) =
          p (H.toRelayChannel.transmit c k w'.1) := congrFun he (some k)
      have hn : p (w.1.2 j) = p (w'.1.2 j) := hz (some j) s hs
      change p (H.toRelayChannel.observed c j w.1) = p (H.toRelayChannel.observed c j w'.1)
      simp only [RelayChannel.observed, map_add, map_sum, map_smul, hm, htx, hn]

end Networks.FullRelayChannel
