import Networks.ExactAlphabet
import Networks.ExactSilentBroadcast
import Networks.ExactAnalog
import Networks.ExactAbsent

/-! Complete local coding for the calibrated relay network with the branch omitted. -/

noncomputable section
namespace Networks.Exact

open Letters.Channel
open scoped BigOperators

variable {k : ℕ} {T C₀ K : ℝ}

/-- The packet has an empty branch word when the branch gain is zero. -/
theorem exists_lower_zero (A : Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (hrT : ∀ i, 0 < r i ∧ r i < 3*T/4)
    (hC : |(∑ i, r i) - C₀| < A.radius) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ G : Gains k (Fin k), G.PositiveDyadic → Matched A G →
      DigitalGains H G 0 δ 2 → LowerInput H G 0 r (A.p (∑ i, r i)) := by
  let p := A.p (∑ i, r i)
  obtain ⟨width, hwid⟩ := exists_broadcast_width k (D A.e) (D A.dg) (j A.l p)
    (f A.l A.u p - j A.l p) (D A.b) 0
  have hgap := Parity.Digital.gap_pos width
  refine ⟨Parity.Digital.gap width, hgap, ?_⟩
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
  have hz0 : z = 0 := by
    rcases hz' with hzero | hlt
    · exact hzero
    · have hD : D 0 = 0 := by norm_num [D]
      rw [Rat.cast_zero, hD] at hlt
      exact (hlt.not_ge hz).elim
  subst z
  obtain ⟨η, N, hη, hanalog⟩ := exists_analog_books H G 0 r p
    (by exact_mod_cast hG.e.1) (by exact_mod_cast hG.dg.1) (by exact_mod_cast hG.b.1)
    (by exact_mod_cast hG.l.1) (by exact_mod_cast hG.mu.1) hp.1 hp.2 hr hw
    s 0 δ hs hs₁ le_rfl (Or.inl rfl) hδ
  refine ⟨η, N, hη, ?_⟩
  intro n hn hN hfit v hv hcard herr
  have hfloor : floorPayloadLength n 0 = 0 := by simp [floorPayloadLength]
  have hall := hanalog n hn hN hfit v hv hcard herr
  rw [hfloor] at hall ⊢
  obtain ⟨B, hbad, htail⟩ := hall
  let L := roundPacket n s (D G.e) (D G.dg) r (j G.l p) (f G.l G.mu p - j G.l p)
  have hfitA : PacketFits L n (D A.e) (D A.dg) r (j A.l p) (f A.l A.u p - j A.l p) (D A.b) := by
    rw [← hm.e, ← hm.dg, ← hm.l, ← hm.u, ← hm.b]
    exact hfit
  have hb : payloadRate n 0 ≤ 0 := by simp [payloadRate]
  obtain ⟨labels⟩ := hwid hfitA hb
  obtain ⟨book⟩ := Parity.Digital.packed width hn
  obtain ⟨digital⟩ := broadcast_books_zero book hn hgap hdigital hG hfit.private_le_parity labels
  exact PacketAssembly.localCoding_zero digital B hfit.private_le_parity hbad htail

end Networks.Exact

#print axioms Networks.Exact.exists_lower_zero
