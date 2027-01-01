import Networks.CutCovarianceNetwork

noncomputable section

namespace Networks.FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The cut output includes the signal from all transmitters after adding the
contribution of the relays outside the cut. -/
theorem cutSignal_apply (H : FullRelayChannel ι) (S : Finset ι) (x : Option ι → ℝ)
    (i : CutIndex.Output S) :
    H.cutSignal S x (Fintype.equivFin _ i) =
      match i with
      | none => (H.direct : ℝ) * x none + ∑ j : ι, (H.sink j : ℝ) * x (some j)
      | some a => (H.source a.val : ℝ) * x none + ∑ j : ι, (H.gain a.val j : ℝ) * x (some j) := by
  have sum_relays (f : ι → ℝ) :
      (∑ j : {j // j ∈ S}, f j.val) + (∑ j : {j // j ∉ S}, f j.val) = ∑ j, f j := by
    have h := Fintype.sum_subtype_add_sum_subtype (· ∈ S) f
    rwa [show Subtype.fintype (· ∈ S) = Finset.Subtype.fintype S from Subsingleton.elim _ _] at h
  let e := Fintype.equivFin (CutIndex.Input S)
  let row := Fintype.equivFin (CutIndex.Output S)
  change (∑ j : Fin (cutInDim S), H.realCrossing S (row.symm (row i)) (e.symm j) *
      x ((e.symm j).map Subtype.val)) +
    (∑ j : {j // j ∉ S}, H.cutOtherGain S (row i) j * x (some j.val)) = _
  rw [row.symm_apply_apply]
  rw [e.symm.sum_comp (fun j => H.realCrossing S i j * x (j.map Subtype.val)),
    Fintype.sum_option]
  cases i with
  | none =>
    simp only [CutIndex.realCrossing, Matrix.map_apply, CutIndex.crossing, Option.map,
      cutOtherGain, row, Equiv.symm_apply_apply]
    rw [add_assoc, sum_relays (fun j => (H.sink j : ℝ) * x (some j))]
  | some a =>
    simp only [CutIndex.realCrossing, Matrix.map_apply, CutIndex.crossing, Option.map,
      cutOtherGain, row, Equiv.symm_apply_apply]
    rw [add_assoc, sum_relays (fun j => (H.gain a.val j : ℝ) * x (some j))]

end Networks.FullRelayChannel
