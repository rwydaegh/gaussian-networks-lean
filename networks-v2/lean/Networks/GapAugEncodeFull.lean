import Networks.GapAugEncode
import Networks.GapAugEncodeCutLaw

/-! Interpretation of the serialized construction in the full model. -/

noncomputable section

namespace Networks.GapAugEncode

open GapCore

theorem nodeCount_decodeFull (d : Network) : (decodeFull d).nodeCount = nodeCount d := by
  simp [FullRelayChannel.nodeCount, CutIndex.nodeCount, nodeCount]

variable {slots : ℕ} {count r m p : ℕ → ℕ}
  {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)}
  (A : GraphAccess count E) (l : Links) (h : Bool → ℚ)

local notation "d(" e ")" => encode (r := r) (m := m) (p := p) A l h e
local notation "idx(" e ")" => relayIndex (r e) (count e) slots (m e) (p e)

theorem decodeFullOn_encode (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    decodeFullOn (d(e)) (idx(e)) =
      (Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e)).withDirect 0 := by
  rw [decodeFullOn, decodeOn_encode A l h e hr hn hs, encode_direct]

theorem decodeFull_capacity (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    (decodeFull (d(e))).averageCapacity =
      (Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e)).averageCapacity := by
  rw [decodeFull, encode_direct, RelayChannel.withDirect_zero_averageCapacity, decode_capacity A l h e hr hn hs]

theorem decodeFull_peak_capacity (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    (decodeFull (d(e))).capacity =
      (Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e)).capacity := by
  rw [decodeFull, encode_direct, RelayChannel.withDirect_zero_capacity]
  have he := RelayChannel.capacity_pullback (idx(e)) (decode (d(e)))
  change (decodeOn (d(e)) (idx(e))).capacity = (decode (d(e))).capacity at he
  rw [decodeOn_encode A l h e hr hn hs] at he
  exact he.symm

theorem decodeFull_cutSetBits (e : ℕ) (hr : 0 < r e) (hn : 0 < count e) (hs : 0 < slots) :
    (decodeFull (d(e))).cutSetBits =
      ((Gap.augChannel (channel (copyEdges (B := Fin (r e)) (E e)) l)
        (fun i => h i.2) (focus hr hn hs) (m e) (p e)).withDirect 0).cutSetBits := by
  rw [decodeFull_eq_pullback_decodeFullOn (d(e)) (idx(e)), FullRelayChannel.cutSetBits_pullback,
    decodeFullOn_encode A l h e hr hn hs]

end Networks.GapAugEncode
