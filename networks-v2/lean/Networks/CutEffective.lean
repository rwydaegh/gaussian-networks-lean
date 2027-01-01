import Networks.CutEffectiveArithmetic
import Networks.CutEffectiveMinimum

/-! A total estimator for the serialized single-source scalar network. -/

namespace Networks.CutEffective

open Capacity GapAugEncode

theorem minCutDet_computable :
    ∃ f : Network → QCode, Computable f ∧ ∀ d, (f d).val = (decodeFull d).minCutDet :=
  minCutDet_computable_of_cuts cutDet_computable

/-- This uses the same branch and half-bit rounding as the rational estimator. -/
def estimateAt (p : Network × ℕ) : QCode :=
  if nodeCount p.1 ≤ Nat.clog 2 (1 + nodeCount p.1 * p.2 ^ 2) then
    (Nat.clog 2 ⌈(decodeFull p.1).minCutDet⌉₊, 0, 1)
  else
    natCode 0

@[simp] theorem decodeFull_nodeCount (d : Network) :
    (decodeFull d).nodeCount = nodeCount d := by
  simp [FullRelayChannel.nodeCount, CutIndex.nodeCount, nodeCount]

theorem estimateAt_val (d : Network) (G : ℕ) :
    (estimateAt (d, G)).val = (decodeFull d).estimateBits G := by
  simp only [estimateAt, FullRelayChannel.estimateBits, decodeFull_nodeCount]
  split <;> norm_num [FullRelayChannel.roundedIndependentBits, QCode.val, natCode]

theorem estimateAt_computable : Computable estimateAt := by
  obtain ⟨f, hf, he⟩ := minCutDet_computable
  have hn := nodeCount_computable.comp (Computable.fst : Computable (Prod.fst : Network × ℕ → Network))
  have hg := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
    (Computable.snd : Computable (Prod.snd : Network × ℕ → ℕ)) (Computable.const 2)
  have harg := Primrec.nat_add.to_comp.comp (Computable.const 1) (Primrec.nat_mul.to_comp.comp hn hg)
  have hbranch := Primrec.nat_le.decide.to_comp.comp hn (clog_computable.comp harg)
  have hround : Computable (fun p : Network × ℕ => Nat.clog 2 (codeCeil (f p.1))) :=
    clog_computable.comp (codeCeil_computable.comp (hf.comp Computable.fst))
  have hcode : Computable (fun p : Network × ℕ => (Nat.clog 2 (codeCeil (f p.1)), 0, 1)) :=
    hround.pair (Computable.const (0, 1))
  refine (hbranch.cond hcode (Computable.const (natCode 0))).of_eq ?_
  intro p
  simp [estimateAt, Bool.cond_eq_ite, he]

/-- Supply the least natural ceiling on the gains of the decoded network. -/
def estimate (d : Network) : QCode := estimateAt (d, gainCeiling d)

theorem estimate_computable : Computable estimate :=
  estimateAt_computable.comp (Computable.id.pair gainCeiling_computable)

theorem estimate_val (d : Network) :
    (estimate d).val = (decodeFull d).estimateBits (gainCeiling d) :=
  estimateAt_val d (gainCeiling d)

end Networks.CutEffective
