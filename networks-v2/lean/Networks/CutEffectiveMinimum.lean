import Networks.CutEffectiveMatrix
import Networks.CutEstimate

/-! A finite search over the relay membership masks. -/

namespace Networks.CutEffective

open Capacity GapAugEncode

private def extendMasks (masks : List (List Bool)) : List (List Bool) :=
  masks.map (false :: ·) ++ masks.map (true :: ·)

private theorem extendMasks_primrec : Primrec extendMasks := by
  have hp (b : Bool) : Primrec (fun masks : List (List Bool) => masks.map (b :: ·)) :=
    Primrec.list_map Primrec.id
      (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂
  exact Primrec.list_append.comp (hp false) (hp true)

private def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => extendMasks (masks n)

private theorem masks_computable : Computable masks := by
  refine (Primrec.nat_rec₁ [[]] (f := fun _ ms => extendMasks ms)
    (extendMasks_primrec.comp Primrec.snd).to₂).to_comp.of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg extendMasks ih

private theorem mem_masks (mask : List Bool) : mask ∈ masks mask.length := by
  induction mask with
  | nil => simp [masks]
  | cons b tail ih => cases b <;> simp [masks, extendMasks, ih]

private theorem cutOf_surj (d : Network) (S : Finset (Fin d.1)) :
    ∃ mask ∈ masks d.1, cutOf d mask = S := by
  let mask : List Bool := List.ofFn fun i : Fin d.1 => decide (i ∈ S)
  have hl : mask.length = d.1 := List.length_ofFn
  have hm := mem_masks mask
  rw [hl] at hm
  refine ⟨mask, hm, ?_⟩
  ext i
  simp [mask, inside, List.getD_eq_getElem?_getD, i.isLt]

private def minCode (a b : QCode) : QCode := if a.val < b.val then a else b

private theorem minCode_computable : Computable₂ minCode :=
  Computable₂.mk ((Computable.cond QCode.lt_comp Computable.fst Computable.snd).of_eq
    fun t => by simp [minCode, Bool.cond_eq_ite])

private theorem minCode_val (a b : QCode) : (minCode a b).val = min a.val b.val := by
  by_cases h : a.val < b.val
  · simp [minCode, h, min_eq_left h.le]
  · simp [minCode, h, min_eq_right (not_lt.mp h)]

private def determinantsMin (f : Network × List Bool → QCode) (d : Network) : ℕ → QCode
  | 0 => f (d, [])
  | k + 1 => minCode (determinantsMin f d k) (f (d, (masks d.1).getD k []))

private theorem determinantsMin_computable {f : Network × List Bool → QCode} (hf : Computable f) :
    Computable₂ (determinantsMin f) := by
  have hd : Computable (Prod.fst : (Network × ℕ) × ℕ × QCode → Network × ℕ) := Computable.fst
  have hn := Computable.fst.comp (Computable.fst.comp hd)
  have hidx : Computable (fun p : (Network × ℕ) × ℕ × QCode => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hmask := (Primrec.list_getD ([] : List Bool)).to_comp.comp (masks_computable.comp hn) hidx
  have step : Computable₂ (fun p : Network × ℕ => fun s : ℕ × QCode =>
      minCode s.2 (f (p.1, (masks p.1.1).getD s.1 []))) :=
    Computable₂.mk (minCode_computable.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Computable.fst.comp hd).pair hmask)))
  have init : Computable (fun p : Network × ℕ => f (p.1, [])) :=
    hf.comp (Computable.fst.pair (Computable.const []))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd init step).of_eq ?_)
  intro p
  induction p.2 with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun q => minCode q (f (p.1, (masks p.1.1).getD k []))) ih

private theorem determinantsMin_lower {f : Network × List Bool → QCode} {d : Network}
    (hf : ∀ mask, (f (d, mask)).val = (decodeFull d).cutDet (cutOf d mask)) (k : ℕ) :
    (decodeFull d).minCutDet ≤ (determinantsMin f d k).val := by
  induction k with
  | zero => rw [determinantsMin, hf]; exact (decodeFull d).minCutDet_le _
  | succ k ih =>
    rw [determinantsMin, minCode_val, hf]
    exact le_min ih ((decodeFull d).minCutDet_le _)

private theorem determinantsMin_le (f : Network × List Bool → QCode) (d : Network)
    {k i : ℕ} (hi : i < k) :
    (determinantsMin f d k).val ≤ (f (d, (masks d.1).getD i [])).val := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [determinantsMin, minCode_val]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (min_le_left _ _).trans (ih h)
    · exact min_le_right _ _

/-- Uniformly coded values of the individual cuts give a uniform code for
their minimum. -/
theorem minCutDet_computable_of_cuts
    (hcut : ∃ f : Network × List Bool → QCode, Computable f ∧ ∀ d mask,
      (f (d, mask)).val = (decodeFull d).cutDet (cutOf d mask)) :
    ∃ f : Network → QCode, Computable f ∧ ∀ d, (f d).val = (decodeFull d).minCutDet := by
  obtain ⟨f, hf, he⟩ := hcut
  refine ⟨fun d => determinantsMin f d (masks d.1).length,
    (determinantsMin_computable hf).comp Computable.id
      (Computable.list_length.comp (masks_computable.comp Computable.fst)), ?_⟩
  intro d
  refine le_antisymm ?_ (determinantsMin_lower (he d) _)
  obtain ⟨S, hS⟩ := (decodeFull d).exists_minCutDet
  obtain ⟨mask, hm, hcut⟩ := cutOf_surj d S
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hle := determinantsMin_le f d hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    hget, he d mask, hcut, ← hS] at hle
  exact hle

end Networks.CutEffective
