import Networks.MatrixWitnessCoordinate

/-! Exact diagonal rank selection and the clipped root coordinate isometry. -/

noncomputable section

namespace Networks.MatrixWitness

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every diagonal coordinate projection contains a diagonal subprojection of
any smaller rank. -/
def prefixSupport (p : α → Prop) [DecidablePred p] (m : ℕ) (i : α) : Prop :=
  ∃ h : p i, (Fintype.equivFin {j // p j} ⟨i, h⟩).val < m

instance prefixSupportDecidable (p : α → Prop) [DecidablePred p] (m : ℕ) :
    DecidablePred (prefixSupport p m) :=
  Classical.decPred _

omit [Fintype α] in
theorem mask_congr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i ↔ q i) : mask p = mask q := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : p i
    · simp [mask, hi, (h i).mp hi]
    · have hq : ¬q i := fun hq => hi ((h i).mpr hq)
      simp [mask, hi, hq]
  · simp [mask, hij]

variable (p : α → Prop) [DecidablePred p]

omit [DecidableEq α] in
theorem prefixSupport_le (m : ℕ) (i : α) (hi : prefixSupport p m i) : p i :=
  hi.choose

theorem prefixSupport_card (m : ℕ) (h : m ≤ Fintype.card {i // p i}) :
    Fintype.card {i // prefixSupport p m i} = m := by
  let e := Fintype.equivFin {j // p j}
  let f : {i // prefixSupport p m i} ≃ Fin m := {
    toFun := fun i => ⟨(e ⟨i.val, i.property.choose⟩).val, i.property.choose_spec⟩
    invFun := fun k =>
      let j := e.symm ⟨k.val, k.isLt.trans_le h⟩
      ⟨j.val, ⟨j.property, by
        change (e j).val < m
        rw [show e j = ⟨k.val, k.isLt.trans_le h⟩ from e.apply_symm_apply _]
        exact k.isLt⟩⟩
    left_inv := fun i => by simp [e]
    right_inv := fun k => by apply Fin.ext; simp [e] }
  exact (Fintype.card_congr f).trans (Fintype.card_fin m)

omit [Fintype α] in
theorem mask_add_split {q : α → Prop} [DecidablePred q] (hle : ∀ i, q i → p i) :
    mask q + mask (fun i => p i ∧ ¬q i) = mask p := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · by_cases hq : q i
    · simp [mask, hq, hle i hq]
    · simp [mask, hq]
  · simp [mask, hij]

theorem mask_sqNorm : ‖mask p‖ ^ 2 = Fintype.card {i // p i} := by
  rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial, mask_transpose,
    mask_sq, trace_mask]

theorem prefixSupport_compl_card (m : ℕ) (h : m ≤ Fintype.card {i // p i}) :
    Fintype.card {i // p i ∧ ¬prefixSupport p m i} = Fintype.card {i // p i} - m := by
  let q : {i // p i} → Prop := fun i => prefixSupport p m i.val
  let e : {i : {i // p i} // q i} ≃ {i // prefixSupport p m i} :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.choose⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : {i : {i // p i} // ¬q i} ≃ {i // p i ∧ ¬prefixSupport p m i} :=
    { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
      invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr f, Fintype.card_subtype_compl, Fintype.card_congr e, prefixSupport_card p m h]

section Root

/-- Two potentially different coordinate supports on a two-copy workspace. -/
def twoSupports (p q : α → Prop) : α ⊕ α → Prop :=
  Sum.elim p q

instance twoSupportsDecidable (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    DecidablePred (twoSupports p q) :=
  fun i => Sum.casesOn i (fun j => inferInstanceAs (Decidable (p j)))
    (fun j => inferInstanceAs (Decidable (q j)))

omit [DecidableEq α] in
theorem twoSupports_card (q : α → Prop) [DecidablePred q] :
    Fintype.card {i // twoSupports p q i} =
      Fintype.card {i // p i} + Fintype.card {i // q i} := by
  let e : {i // twoSupports p q i} ≃ {i // p i} ⊕ {i // q i} := {
    toFun := fun ⟨i, hi⟩ =>
      match i, hi with
      | .inl j, hj => .inl ⟨j, hj⟩
      | .inr j, hj => .inr ⟨j, hj⟩
    invFun := fun i =>
      match i with
      | .inl ⟨j, hj⟩ => ⟨Sum.inl j, hj⟩
      | .inr ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩
    left_inv := fun ⟨i, _⟩ => by cases i <;> rfl
    right_inv := fun i => by cases i <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

omit [Fintype α] in
theorem twoSupports_mask (q : α → Prop) [DecidablePred q] :
    mask (twoSupports p q) = fromBlocks (mask p) 0 0 (mask q) := by
  ext i j
  cases i <;> cases j <;> simp [mask, twoSupports, diagonal_apply] <;> split <;> simp_all

def wholeSupport (m : ℕ) : α → Prop := prefixSupport (fun _ : α => True) m

instance wholeSupportDecidable (m : ℕ) : DecidablePred (wholeSupport (α := α) m) :=
  prefixSupportDecidable _ _

theorem wholeSupport_card (m : ℕ) (h : m ≤ Fintype.card α) :
    Fintype.card {i // wholeSupport (α := α) m i} = m := by
  apply prefixSupport_card
  simpa only [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ : α => trivial))] using h

/-- The first copy of the root fits completely. The second copy provides
as many more vectors as can fit in the ambient space. -/
def rootClip : ℕ :=
  min (Fintype.card {i // p i}) (Fintype.card α - Fintype.card {i // p i})

omit [DecidableEq α] in
theorem rootClip_sum :
    Fintype.card {i // p i} + rootClip p =
      min (2 * Fintype.card {i // p i}) (Fintype.card α) := by
  have hp := Fintype.card_subtype_le p
  unfold rootClip
  omega

/-- The receiving projection has the clipped rank in the original ambient space. -/
def rootReward : Matrix α α ℝ :=
  mask (wholeSupport (Fintype.card {i // p i} + rootClip p))

theorem rootReward_projection : Capacity.Edge.IsProjection (rootReward p) :=
  mask_projection _

theorem rootReward_trace :
    (rootReward p).trace = (min (2 * Fintype.card {i // p i}) (Fintype.card α) : ℕ) := by
  rw [rootReward, trace_mask, wholeSupport_card, rootClip_sum]
  exact (rootClip_sum p).trans_le (min_le_right _ _)

def rootMatching :
    {i : α // wholeSupport (Fintype.card {i // p i} + rootClip p) i} ≃
      {i // twoSupports p (prefixSupport p (rootClip p)) i} :=
  equivOfCardEq (by
    rw [wholeSupport_card _ ((rootClip_sum p).trans_le (min_le_right _ _)),
      twoSupports_card, prefixSupport_card p (rootClip p) (min_le_left _ _)])

def rootMap : Matrix α (α ⊕ α) ℝ :=
  partialIso (rootMatching p)

theorem rootMap_range :
    rootMap p * (rootMap p)ᵀ = rootReward p :=
  partial_range_gram _

theorem rootMap_source :
    (rootMap p)ᵀ * rootMap p = fromBlocks (mask p) 0 0 (mask (prefixSupport p (rootClip p))) := by
  rw [rootMap, partial_source_gram, twoSupports_mask]

theorem rootMap_missing :
    ‖mask (prefixSupport p (rootClip p)) - mask p‖ ^ 2 =
      (2 * Fintype.card {i // p i} - min (2 * Fintype.card {i // p i}) (Fintype.card α) : ℕ) := by
  have hsplit := mask_add_split p (prefixSupport_le p (rootClip p))
  have he : mask (prefixSupport p (rootClip p)) - mask p =
      -mask (fun i => p i ∧ ¬ prefixSupport p (rootClip p) i) := by
    rw [← hsplit]
    abel
  rw [he, norm_neg, mask_sqNorm, prefixSupport_compl_card p (rootClip p) (min_le_left _ _)]
  exact_mod_cast (show Fintype.card {i // p i} - rootClip p =
    2 * Fintype.card {i // p i} - min (2 * Fintype.card {i // p i}) (Fintype.card α) by
      have hh := rootClip_sum p
      omega)

end Root

end Networks.MatrixWitness
