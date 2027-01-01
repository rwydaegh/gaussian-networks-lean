import Networks.ExactAlphabet
import Networks.ExactBroadcast
import Networks.ExactAnalog
import Networks.ExactAssemble

/-! Complete local coding for the calibrated relay network with a positive branch. -/

noncomputable section
namespace Networks.Exact

open Letters.Channel
open scoped BigOperators

variable {k : ℕ} {T C₀ K : ℝ}

/-- Fix the separation before choosing the gains. Each choice of rate
backoff and error tolerance then determines a block-length threshold. -/
theorem exists_lower_complete (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ) (hg : 0 < g) (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Gains k (Fin k), G.PositiveDyadic → Matched A G →
      DigitalGains H G g δ 2 → LowerInput H G g r (A.p (∑ i, r i)) := by
  let p := A.p (∑ i, r i)
  obtain ⟨width, hwid⟩ := exists_broadcast_width k (D A.e) (D A.dg) (j A.l p)
    (f A.l A.u p - j A.l p) (D A.b) (D g)
  refine ⟨Parity.Digital.gap width, Parity.Digital.gap_pos width, ?_⟩
  intro G hG hm hdigital
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ D G.dg := by
    intro i
    rw [hm.dg]
    have hi : r i < T := by linarith only [(hrT i).2, A.hT]
    exact ⟨(hrT i).1.le, (hi.trans A.hdT.1).le⟩
  have hw : D G.b = (k : ℝ) * D G.dg - ∑ i, r i + (f G.l G.mu p - j G.l p) := by
    rw [hm.b, hm.dg, hm.l, hm.u]
    linarith only [(A.split hC).2.1]
  have hp := A.power hC
  unfold LowerInput
  dsimp only
  intro s z δ hs hs₁ hz hz' hδ
  obtain ⟨η, N, hη, hanalog⟩ := exists_analog_books H G g r p
    (by exact_mod_cast hG.e.1) (by exact_mod_cast hG.dg.1) (by exact_mod_cast hG.b.1)
    (by exact_mod_cast hG.l.1) (by exact_mod_cast hG.mu.1) hp.1 hp.2 hr hw
    s z δ hs hs₁ hz hz' hδ
  refine ⟨η, N, hη, ?_⟩
  intro n hn hN hfit v hv hcard herr
  obtain ⟨B, hbad, htail⟩ := hanalog n hn hN hfit v hv hcard herr
  have hzcap : z ≤ D g := by
    rcases hz' with hzero | hlt
    · exact hzero ▸ D_nonneg g
    · exact hlt.le
  have hb : payloadRate n (floorPayloadLength n z) ≤ D g :=
    (floorPayloadLength_bounds hn hz).2.trans hzcap
  let L := roundPacket n s (D G.e) (D G.dg) r (j G.l p) (f G.l G.mu p - j G.l p)
  have hfitA : PacketFits L n (D A.e) (D A.dg) r (j A.l p) (f A.l A.u p - j A.l p) (D A.b) := by
    rw [← hm.e, ← hm.dg, ← hm.l, ← hm.u, ← hm.b]
    exact hfit
  obtain ⟨labels⟩ := hwid hfitA hb
  obtain ⟨book⟩ := Parity.Digital.packed width hn
  obtain ⟨digital⟩ := broadcast_books book hn hdigital hG hg.ne' hfit.private_le_parity labels
  exact PacketAssembly.localCoding digital B hfit.private_le_parity hg.ne' hbad htail

end Networks.Exact

#print axioms Networks.Exact.exists_lower_complete
