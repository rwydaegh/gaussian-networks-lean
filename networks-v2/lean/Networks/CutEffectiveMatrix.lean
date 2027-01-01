import Networks.GapAugEncodeCodec
import Networks.CutEffectivePadding
import Capacity.LengthDet

/-! Uniform rational matrix access for finite cuts in the serialized network. -/

namespace Networks.CutEffective

open Capacity Capacity.LengthGrid GapAugEncode Matrix

/-- Decode the acyclic relay table and its direct source-to-sink link. -/
def decodeFull (d : Network) : FullRelayChannel (Fin d.1) :=
  (decode d).withDirect d.2.1.val

/-- Read the membership bit. Short masks leave the missing relays outside the cut. -/
def inside (mask : List Bool) (i : ℕ) : Bool := mask.getD i false

/-- The cut corresponding to the membership mask. -/
def cutOf (d : Network) (mask : List Bool) : Finset (Fin d.1) :=
  Finset.univ.filter fun i => inside mask i.val

@[simp] theorem mem_cutOf (d : Network) (mask : List Bool) (i : Fin d.1) :
    i ∈ cutOf d mask ↔ inside mask i.val = true := by
  simp [cutOf]

/-- Terminal index zero is the source column and the sink row. Each relay has
index one plus its table index. Rows inside the cut and columns outside it
carry zeros. -/
private def crossingCode (d : Network) (mask : List Bool) (i j : ℕ) : QCode :=
  if i = 0 then
    if j = 0 then d.2.1 else
      if inside mask (j - 1) then (rowAt d (j - 1)).2.2.1 else natCode 0
  else if inside mask (i - 1) then natCode 0
  else if j = 0 then (rowAt d (i - 1)).2.1
  else if inside mask (j - 1) then gainAt d (i - 1) (j - 1)
  else natCode 0

private abbrev Input := Network × List Bool

private theorem crossingCode_computable :
    Computable (fun t : Input × ℕ × ℕ => crossingCode t.1.1 t.1.2 t.2.1 t.2.2) := by
  have hd : Computable (fun t : Input × ℕ × ℕ => t.1.1) := Computable.fst.comp Computable.fst
  have hm : Computable (fun t : Input × ℕ × ℕ => t.1.2) := Computable.snd.comp Computable.fst
  have hi : Computable (fun t : Input × ℕ × ℕ => t.2.1) := Computable.fst.comp Computable.snd
  have hj : Computable (fun t : Input × ℕ × ℕ => t.2.2) := Computable.snd.comp Computable.snd
  have hi' := Primrec.nat_sub.to_comp.comp hi (Computable.const 1)
  have hj' := Primrec.nat_sub.to_comp.comp hj (Computable.const 1)
  have hi0 := Primrec.eq.decide.to_comp.comp hi (Computable.const 0)
  have hj0 := Primrec.eq.decide.to_comp.comp hj (Computable.const 0)
  have hmi := (Primrec.list_getD false).to_comp.comp hm hi'
  have hmj := (Primrec.list_getD false).to_comp.comp hm hj'
  have hdirect := Computable.fst.comp (Computable.snd.comp hd)
  have hsource := Computable.fst.comp (Computable.snd.comp (rowAt_computable.comp hd hi'))
  have hsink := Computable.fst.comp (Computable.snd.comp
    (Computable.snd.comp (rowAt_computable.comp hd hj')))
  have hgain := gainAt_computable.comp (hd.pair (hi'.pair hj'))
  have hz : Computable (fun _ : Input × ℕ × ℕ => natCode 0) := Computable.const _
  refine (hi0.cond (hj0.cond hdirect (hmj.cond hsink hz))
    (hmi.cond hz (hj0.cond hsource (hmj.cond hgain hz)))).of_eq ?_
  intro t
  simp [crossingCode, inside, Bool.cond_eq_ite]

private def dim (t : Input) : ℕ := t.1.1 + 1

/-- The rectangular crossing matrix in a shared square indexing. -/
noncomputable def codedCrossing (d : Network) (mask : List Bool) :
    Matrix (Fin (d.1 + 1)) (Fin (d.1 + 1)) ℝ :=
  Matrix.of fun i j => ((crossingCode d mask i.val j.val).val : ℝ)

private theorem codedCrossing_computable :
    MatrixComputable (fun t : Input => codedCrossing t.1 t.2) :=
  ⟨_, crossingCode_computable, fun _ _ _ => rfl⟩

/-- The determinant of the square padded covariance has a uniform rational code. -/
theorem codedGramDet_computable :
    ∃ f : Network × List Bool → QCode, Computable f ∧ ∀ d mask,
      ((f (d, mask)).val : ℝ) = (1 + codedCrossing d mask * (codedCrossing d mask)ᵀ).det := by
  have hd : Computable dim := Computable.succ.comp (Computable.fst.comp Computable.fst)
  obtain ⟨f, hf, he⟩ := ((MatrixComputable.one dim).add
    (codedCrossing_computable.mul codedCrossing_computable.transpose hd)).det hd
  exact ⟨f, hf, fun d mask => he (d, mask)⟩

private theorem codedCrossing_eq (d : Network) (mask : List Bool) :
    codedCrossing d mask =
      (maskedCrossing (decodeFull d) (cutOf d mask)).submatrix
        (finSuccEquiv d.1) (finSuccEquiv d.1) := by
  ext i j
  refine Fin.cases ?_ (fun v => ?_) i <;> refine Fin.cases ?_ (fun u => ?_) j
  · rfl
  · cases h : inside mask u.val <;>
      simp [codedCrossing, crossingCode, maskedCrossing, h, decodeFull,
        RelayChannel.withDirect, decode, decodeOn, Fin.val_succ]
  · cases h : inside mask v.val <;>
      simp [codedCrossing, crossingCode, maskedCrossing, h, decodeFull,
        RelayChannel.withDirect, decode, decodeOn, Fin.val_succ]
  · cases hv : inside mask v.val <;> cases hu : inside mask u.val <;>
      simp [codedCrossing, crossingCode, maskedCrossing, hv, hu, decodeFull,
        RelayChannel.withDirect, decode_gainAt, Fin.val_succ]

/-- Every coded cut has a uniform exact rational determinant. -/
theorem cutDet_computable :
    ∃ f : Network × List Bool → QCode, Computable f ∧ ∀ d mask,
      (f (d, mask)).val = (decodeFull d).cutDet (cutOf d mask) := by
  obtain ⟨f, hf, he⟩ := codedGramDet_computable
  refine ⟨f, hf, fun d mask => ?_⟩
  have h := he d mask
  rw [codedCrossing_eq, CutIndex.det_gram_submatrix, maskedCrossing_det] at h
  exact_mod_cast h

end Networks.CutEffective
