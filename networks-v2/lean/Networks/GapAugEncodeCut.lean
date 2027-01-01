import Networks.GapAugEncodeReindex
import Networks.CutEstimate

/-! Relabeling for the full channel and its Gaussian cut matrices. -/

namespace Networks.CutIndex

variable {ι κ : Type}

/-- Relabel the transmitting side by the same bijection as the relays. -/
def cutMap (e : ι ≃ κ) (S : Finset ι) : Finset κ := S.map e.toEmbedding

@[simp] theorem mem_cutMap (e : ι ≃ κ) (S : Finset ι) (i : ι) :
    e i ∈ cutMap e S ↔ i ∈ S := by simp [cutMap]

@[simp] theorem cutMap_symm (e : ι ≃ κ) (S : Finset ι) :
    cutMap e.symm (cutMap e S) = S := by
  ext i
  simp [cutMap]

def insideEquiv (e : ι ≃ κ) (S : Finset ι) :
    {i // i ∈ S} ≃ {j // j ∈ cutMap e S} :=
  e.subtypeEquiv (fun i => (mem_cutMap e S i).symm)

def outsideEquiv (e : ι ≃ κ) (S : Finset ι) :
    {i // i ∉ S} ≃ {j // j ∉ cutMap e S} :=
  e.subtypeEquiv (fun i => not_congr (mem_cutMap e S i).symm)

def inputEquiv (e : ι ≃ κ) (S : Finset ι) : Input S ≃ Input (cutMap e S) :=
  Equiv.optionCongr (insideEquiv e S)

def outputEquiv (e : ι ≃ κ) (S : Finset ι) : Output S ≃ Output (cutMap e S) :=
  Equiv.optionCongr (outsideEquiv e S)

@[simp] theorem insideEquiv_val (e : ι ≃ κ) (S : Finset ι) (i : {i // i ∈ S}) :
    (insideEquiv e S i).val = e i.val := rfl

@[simp] theorem outsideEquiv_val (e : ι ≃ κ) (S : Finset ι) (i : {i // i ∉ S}) :
    (outsideEquiv e S i).val = e i.val := rfl

end Networks.CutIndex

namespace Networks.FullRelayChannel

open Matrix CutIndex

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Relabel the relay rows and columns. The direct gain has no relay label. -/
def pullback (e : ι ≃ κ) (H : FullRelayChannel κ) : FullRelayChannel ι :=
  (H.toRelayChannel.pullback e).withDirect H.direct

@[simp] theorem pullback_symm_pullback (e : ι ≃ κ) (H : FullRelayChannel κ) :
    pullback e.symm (pullback e H) = H := by
  cases H
  simp [pullback, RelayChannel.withDirect]

section Cuts

variable [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (H : FullRelayChannel κ)

theorem crossing_pullback (S : Finset ι) :
    (pullback e H).crossing S =
      (H.crossing (cutMap e S)).submatrix (outputEquiv e S) (inputEquiv e S) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem realCrossing_pullback (S : Finset ι) :
    (pullback e H).realCrossing S =
      (H.realCrossing (cutMap e S)).submatrix (outputEquiv e S) (inputEquiv e S) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem cutDet_pullback (S : Finset ι) : (pullback e H).cutDet S = H.cutDet (cutMap e S) := by
  have he : (((pullback e H).cutDet S : ℚ) : ℝ) = (H.cutDet (cutMap e S) : ℝ) := by
    rw [cast_cutDet, cast_cutDet, realCrossing_pullback]
    exact det_gram_submatrix _ _ _
  exact_mod_cast he

theorem cutBits_pullback (S : Finset ι) : (pullback e H).cutBits S = H.cutBits (cutMap e S) := by
  simp [cutBits, cutDet_pullback]

private theorem minCutDet_le_pullback :
    H.minCutDet ≤ (pullback e H).minCutDet := by
  obtain ⟨S, hS⟩ := (pullback e H).exists_minCutDet
  rw [hS, cutDet_pullback]
  exact H.minCutDet_le (cutMap e S)

theorem minCutDet_pullback : (pullback e H).minCutDet = H.minCutDet := by
  apply le_antisymm _ (minCutDet_le_pullback e H)
  simpa only [pullback_symm_pullback] using minCutDet_le_pullback e.symm (pullback e H)

theorem independentBits_pullback : (pullback e H).independentBits = H.independentBits := by
  rw [independentBits, independentBits, minCutDet_pullback]

end Cuts

end Networks.FullRelayChannel

namespace Networks.GapAugEncode

noncomputable section

/-- Interpret the direct gain in the same table used by the approximation algorithm. -/
def decodeFull (d : Network) : FullRelayChannel (Fin d.1) :=
  (decode d).withDirect d.2.1.val

def decodeFullOn {ι : Type} [Fintype ι] (d : Network) (index : ι ≃ Fin d.1) :
    FullRelayChannel ι :=
  (decodeOn d index).withDirect d.2.1.val

theorem decodeFullOn_eq_pullback {ι : Type} [Fintype ι] (d : Network) (index : ι ≃ Fin d.1) :
    decodeFullOn d index = (decodeFull d).pullback index := rfl

theorem decodeFull_eq_pullback_decodeFullOn {ι : Type} [Fintype ι] (d : Network)
    (index : ι ≃ Fin d.1) :
    decodeFull d = (decodeFullOn d index).pullback index.symm := by
  rw [decodeFullOn_eq_pullback, FullRelayChannel.pullback_symm_pullback]

end

end Networks.GapAugEncode
