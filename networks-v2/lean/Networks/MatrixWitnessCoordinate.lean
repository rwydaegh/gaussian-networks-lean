import Networks.MatrixLowerClock
import Networks.MatrixCyclicBits
import Networks.MatrixClock
import Networks.Gram
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Coordinate projections and partial isometries for the finite clock witnesses. -/

noncomputable section

namespace Networks.MatrixWitness

open Matrix
open scoped Matrix

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
open scoped Matrix.Norms.L2Operator in
theorem contract_of_gram {C : Matrix β α ℝ} {P : Matrix α α ℝ}
    (hC : Cᵀ * C = P) (hP : Capacity.Edge.IsProjection P) : ‖C‖ ≤ 1 := by
  have hp := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] at hp
  have hpn : ‖P‖ ≤ 1 := by nlinarith [norm_nonneg P, sq_nonneg (‖P‖ - 1)]
  have hc := Matrix.l2_opNorm_conjTranspose_mul_self C
  rw [conjTranspose_eq_transpose_of_trivial, hC] at hc
  by_contra! h
  nlinarith [sq_nonneg (‖C‖ - 1)]

/-- Diagonal projection onto a designated set of basis vectors. -/
def mask (p : α → Prop) [DecidablePred p] : Matrix α α ℝ :=
  diagonal (fun i => if p i then 1 else 0)

omit [Fintype α] in
@[simp] theorem mask_transpose (p : α → Prop) [DecidablePred p] : (mask p)ᵀ = mask p := by
  simp [mask]

@[simp] theorem mask_sq (p : α → Prop) [DecidablePred p] : mask p * mask p = mask p := by
  rw [mask, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : p i <;> simp [h]

theorem mask_projection (p : α → Prop) [DecidablePred p] :
    Capacity.Edge.IsProjection (mask p) :=
  ⟨mask_transpose _, mask_sq _⟩

@[simp] theorem trace_mask (p : α → Prop) [DecidablePred p] :
    (mask p).trace = Fintype.card {i // p i} := by
  simp [mask, Matrix.trace, Fintype.card_subtype]

omit [Fintype α] in
@[simp] theorem one_sub_mask (p : α → Prop) [DecidablePred p] :
    1 - mask p = mask (fun i => ¬p i) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · by_cases hi : p i <;> simp [mask, hi]
  · simp [mask, hij]

/-- View a bijection of coordinate supports as a partial permutation. -/
def supportedEquiv {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) : β ≃. α where
  toFun j := if h : q j then some (e ⟨j, h⟩).val else none
  invFun i := if h : p i then some (e.symm ⟨i, h⟩).val else none
  inv j i := by
    by_cases hj : q j <;> by_cases hi : p i
    · simp only [dite_eq_left hj, dite_eq_left hi, Option.some.injEq]
      constructor
      · intro h
        have h' : e.symm ⟨i, hi⟩ = ⟨j, hj⟩ := Subtype.ext h
        exact congrArg Subtype.val (e.symm_apply_eq.mp h').symm
      · intro h
        have h' : e ⟨j, hj⟩ = ⟨i, hi⟩ := Subtype.ext h
        exact congrArg Subtype.val ((e.eq_symm_apply.mpr h')).symm
    · have hh : (e ⟨j, hj⟩).val ≠ i := fun h => hi (h ▸ (e ⟨j, hj⟩).property)
      simp [hj, hi, hh]
    · have hh : (e.symm ⟨i, hi⟩).val ≠ j := fun h => hj (h ▸ (e.symm ⟨i, hi⟩).property)
      simp [hj, hi, hh]
    · simp [hj, hi]

/-- The matrix of a coordinate partial isometry, with columns in its source. -/
def partialIso {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) : Matrix β α ℝ :=
  (supportedEquiv e).toMatrix

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem partial_apply {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) (j i) :
    partialIso e j i = if h : q j then (if (e ⟨j, h⟩).val = i then 1 else 0) else 0 := by
  by_cases h : q j <;> simp [partialIso, supportedEquiv, h, eq_comm]

omit [Fintype α] [Fintype β] in
@[simp] theorem partial_transpose {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) :
    (partialIso e)ᵀ = partialIso e.symm := by
  rw [partialIso, ← PEquiv.toMatrix_symm]
  rfl

omit [Fintype β] in
@[simp] theorem partial_range_gram {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q] (e : {j // q j} ≃ {i // p i}) :
    partialIso e * (partialIso e)ᵀ = mask q := by
  rw [partialIso, ← PEquiv.toMatrix_symm, ← PEquiv.toMatrix_trans]
  ext j j'
  by_cases h : q j
  · have hj : supportedEquiv e j = some (e ⟨j, h⟩).val := by simp [supportedEquiv, h]
    have hi : (supportedEquiv e).symm (e ⟨j, h⟩).val = some j :=
      ((supportedEquiv e).inv _ _).mpr hj
    rcases eq_or_ne j j' with rfl | he
    · simp [PEquiv.trans, hj, hi, mask, h]
    · simp [PEquiv.trans, hj, hi, mask, he]
  · have hj : supportedEquiv e j = none := by simp [supportedEquiv, h]
    rcases eq_or_ne j j' with rfl | he
    · simp [PEquiv.trans, hj, mask, h]
    · simp [PEquiv.trans, hj, mask, he]

omit [Fintype α] in
@[simp] theorem partial_source_gram {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q] (e : {j // q j} ≃ {i // p i}) :
    (partialIso e)ᵀ * partialIso e = mask p := by
  simpa only [partial_transpose, Equiv.symm_symm] using partial_range_gram e.symm

def equivOfCardEq {γ δ : Type*} [Fintype γ] [Fintype δ]
    (h : Fintype.card γ = Fintype.card δ) : γ ≃ δ :=
  (Fintype.equivFinOfCardEq h).trans (Fintype.equivFin δ).symm

/-- Extend a bijection of coordinate supports to the complements as well. -/
def extend {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) : Equiv.Perm α :=
  let hc : Fintype.card {j // ¬q j} = Fintype.card {i // ¬p i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e]
  (Equiv.sumCompl q).symm.trans ((e.sumCongr (equivOfCardEq hc)).trans (Equiv.sumCompl p))

omit [DecidableEq α] in
@[simp] theorem extend_on {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) (j : {j // q j}) : extend e j = (e j).val := by
  have h : (Equiv.sumCompl q).symm j.val = Sum.inl j :=
    (Equiv.sumCompl q).symm_apply_eq.mpr rfl
  simp only [extend, Equiv.trans_apply, h]
  rfl

/-- The extension times the source projection is exactly the partial isometry. -/
theorem extend_mul_mask {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) :
    (extend e).permMatrix ℝ * mask p = partialIso e := by
  ext j i
  by_cases hj : q j
  · have he := extend_on e ⟨j, hj⟩
    rw [mask, mul_diagonal, partial_apply, dite_eq_left hj]
    change (ite (i ∈ (extend e).toPEquiv j) 1 0 : ℝ) * (if p i then 1 else 0) =
      if (e ⟨j, hj⟩).val = i then 1 else 0
    by_cases h : (e ⟨j, hj⟩).val = i
    · have hp : p i := h ▸ (e ⟨j, hj⟩).property
      simp [Equiv.toPEquiv_apply, he, h, hp]
    · simp [Equiv.toPEquiv_apply, he, h]
  · rw [mask, mul_diagonal, partial_apply, dite_eq_right hj]
    change (ite (i ∈ (extend e).toPEquiv j) 1 0 : ℝ) * (if p i then 1 else 0) = 0
    by_cases hi : p i
    · have hp : ¬ p (extend e j) := by
        have h : (Equiv.sumCompl q).symm j = Sum.inr ⟨j, hj⟩ :=
          (Equiv.sumCompl q).symm_apply_eq.mpr rfl
        simp only [extend, Equiv.trans_apply, h]
        exact (equivOfCardEq
          (γ := {j // ¬q j}) (δ := {i // ¬p i}) _ ⟨j, hj⟩).property
      have hh : extend e j ≠ i := fun h => hp (h.symm ▸ hi)
      simp [Equiv.toPEquiv_apply, hi, hh]
    · simp [hi]

section Levels

variable {N : ℕ} (size : Fin (N + 1) → ℕ)

/-- The workspace coordinate space. The common bit rings are an independent factor. -/
abbrev Work := Σ n : Fin (N + 1), Fin (size n)

abbrev Later := {i : Work size // i.1 ≠ 0}

abbrev Earlier := {i : Work size // i.1 ≠ Fin.last N}

private def laterIndex : Fin N ≃ {n : Fin (N + 1) // n ≠ 0} where
  toFun n := ⟨n.succ, Fin.succ_ne_zero n⟩
  invFun n := n.val.pred n.property
  left_inv n := Fin.pred_succ n
  right_inv n := Subtype.ext (Fin.succ_pred n.val n.property)

private def earlierIndex : Fin N ≃ {n : Fin (N + 1) // n ≠ Fin.last N} where
  toFun n := ⟨n.castSucc, Fin.castSucc_ne_last n⟩
  invFun n := n.val.castPred n.property
  left_inv _ := Fin.castPred_castSucc
  right_inv _ := Subtype.ext (Fin.castSucc_castPred _ _)

private def laterEquiv : (Σ n : Fin N, Fin (size n.succ)) ≃ Later size :=
  (Equiv.sigmaCongrLeft (β := fun n : {n : Fin (N + 1) // n ≠ 0} => Fin (size n.val))
    laterIndex).trans (Equiv.subtypeSigmaEquiv (fun n => Fin (size n)) (· ≠ 0)).symm

private def earlierEquiv : (Σ n : Fin N, Fin (size n.castSucc)) ≃ Earlier size :=
  (Equiv.sigmaCongrLeft (β := fun n : {n : Fin (N + 1) // n ≠ Fin.last N} => Fin (size n.val))
    earlierIndex).trans (Equiv.subtypeSigmaEquiv (fun n => Fin (size n)) (· ≠ Fin.last N)).symm

/-- At each step pair both copies of the next level with the current one. -/
def branches (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) :
    Fin 2 × Later size ≃ Earlier size :=
  (Equiv.prodCongr (Equiv.refl _) (laterEquiv size).symm).trans
    ((Equiv.prodComm _ _).trans ((Equiv.sigmaProdDistrib _ _).trans
      ((Equiv.sigmaCongrRight fun n => (Equiv.prodComm _ _).trans
        ((finProdFinEquiv : Fin 2 × Fin (size n.succ) ≃ _).trans (finCongr (hs n).symm))).trans
        (earlierEquiv size))))

theorem branch_level (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (i : Later size) :
    ((branches size hs (s, i)).val.1 : ℕ) + 1 = i.val.1 := by
  obtain ⟨⟨n, x⟩, rfl⟩ := (laterEquiv size).surjective i
  have h := (laterEquiv size).symm_apply_apply ⟨n, x⟩
  simp only [branches, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, h]
  rfl

variable {size}

/-- The receiving coordinates of branch s. -/
def branchSupport (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (i : Work size) : Prop :=
  ∃ x : Later size, (branches size hs (s, x)).val = i

local instance branchSupportDecidable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) : DecidablePred (branchSupport hs s) :=
  Classical.decPred _

def branchEquiv (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    {i // branchSupport hs s i} ≃ Later size :=
  (Equiv.ofInjective (fun x : Later size => (branches size hs (s, x)).val)
    (fun _ _ h => (Prod.mk.inj (Equiv.injective _ (Subtype.ext h))).2)).symm

theorem branch_equiv_level (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (i : {i // branchSupport hs s i}) :
    (i.val.1 : ℕ) + 1 = (branchEquiv hs s i).val.1 := by
  obtain ⟨x, rfl⟩ := (branchEquiv hs s).symm.surjective i
  rw [Equiv.apply_symm_apply]
  exact branch_level size hs s x

theorem branch_disjoint (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    {s t : Fin 2} (hst : s ≠ t) (i : Work size) :
    ¬ (branchSupport hs s i ∧ branchSupport hs t i) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  exact hst (Prod.mk.inj ((branches size hs).injective (Subtype.ext (hx.trans hy.symm)))).1

theorem branch_cover (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (i : Work size) :
    (branchSupport hs 0 i ∨ branchSupport hs 1 i) ↔ i.1 ≠ Fin.last N := by
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact (branches size hs (0, x)).property
    · exact (branches size hs (1, x)).property
  · intro h
    obtain ⟨⟨s, x⟩, he⟩ := (branches size hs).surjective ⟨i, h⟩
    fin_cases s
    · exact Or.inl ⟨x, congrArg Subtype.val he⟩
    · exact Or.inr ⟨x, congrArg Subtype.val he⟩

end Levels

section Coordinate

variable {p : α → Prop} {q t : β → Prop}
  [DecidablePred p] [DecidablePred q] [DecidablePred t]

omit [Fintype β] in
/-- Transport a diagonal operator through a partial permutation. -/
theorem partial_diagonal (e : {j // q j} ≃ {i // p i}) (a : α → ℝ) :
    partialIso e * diagonal a * (partialIso e)ᵀ =
      diagonal (fun j => if h : q j then a (e ⟨j, h⟩).val else 0) := by
  ext j j'
  rw [show (partialIso e)ᵀ = (supportedEquiv e).symm.toMatrix from (PEquiv.toMatrix_symm _).symm]
  rw [PEquiv.mul_toMatrix_apply]
  by_cases h : q j'
  · have hh : supportedEquiv e j' = some (e ⟨j', h⟩).val := by simp [supportedEquiv, h]
    rw [PEquiv.symm_symm, hh]
    change (partialIso e * diagonal a) j (e ⟨j', h⟩).val = _
    rw [mul_diagonal, partial_apply]
    rcases eq_or_ne j j' with rfl | hne
    · simp [h]
    · by_cases hj : q j
      · have he : (e ⟨j, hj⟩).val ≠ (e ⟨j', h⟩).val :=
          fun hv => hne (congrArg Subtype.val (e.injective (Subtype.ext hv)))
        simp [hj, he, diagonal_apply_ne _ hne]
      · simp [hj, diagonal_apply_ne _ hne]
  · have hh : supportedEquiv e j' = none := by simp [supportedEquiv, h]
    rw [PEquiv.symm_symm, hh]
    rcases eq_or_ne j j' with rfl | hne
    · simp [h]
    · simp [diagonal_apply_ne _ hne]

theorem partial_diagonal_commutation (e : {j // q j} ≃ {i // p i}) (a : α → ℝ)
    (b : β → ℝ) (c : ℝ) (h : ∀ j : {j // q j}, b j = c * a (e j)) :
    diagonal b * partialIso e = c • (partialIso e * diagonal a) := by
  ext j i
  rw [Matrix.smul_apply, diagonal_mul, mul_diagonal, partial_apply]
  change _ = c * _
  by_cases hj : q j
  · rw [dite_eq_left hj]
    by_cases hi : (e ⟨j, hj⟩).val = i
    · simpa [hi] using h ⟨j, hj⟩
    · simp [hi]
  · simp [hj]

omit [Fintype α] in
/-- Partial permutations with disjoint ranges have zero mixed source Gram. -/
theorem partial_orthogonal (e : {j // q j} ≃ {i // p i})
    (f : {j // t j} ≃ {i // p i}) (h : ∀ j, ¬ (q j ∧ t j)) :
    (partialIso e)ᵀ * partialIso f = 0 := by
  rw [partialIso, ← PEquiv.toMatrix_symm, partialIso, ← PEquiv.toMatrix_trans]
  have hz : (supportedEquiv e).symm.trans (supportedEquiv f) = ⊥ := by
    ext i
    by_cases hi : p i
    · have hq : q (e.symm ⟨i, hi⟩).val := (e.symm ⟨i, hi⟩).property
      have ht : ¬ t (e.symm ⟨i, hi⟩).val := fun he => h _ ⟨hq, he⟩
      simp [PEquiv.trans, PEquiv.symm, supportedEquiv, hi, ht]
    · simp [PEquiv.trans, PEquiv.symm, supportedEquiv, hi]
  rw [hz, PEquiv.toMatrix_bot]

end Coordinate

section SpatialClock
attribute [local instance] branchSupportDecidable

open scoped Kronecker

variable {N : ℕ} {size : Fin (N + 1) → ℕ}
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Lift a support bijection and leave the common bit coordinate unchanged. -/
def tensorEquiv {p q : α → Prop} (e : {j // q j} ≃ {i // p i}) :
    {j : α × Ω // q j.1} ≃ {i : α × Ω // p i.1} where
  toFun j := ⟨((e ⟨j.val.1, j.property⟩).val, j.val.2), (e ⟨j.val.1, j.property⟩).property⟩
  invFun i := ⟨((e.symm ⟨i.val.1, i.property⟩).val, i.val.2), (e.symm ⟨i.val.1, i.property⟩).property⟩
  left_inv := fun _ => Subtype.ext (Prod.ext (congrArg Subtype.val (e.symm_apply_apply _)) rfl)
  right_inv := fun _ => Subtype.ext (Prod.ext (congrArg Subtype.val (e.apply_symm_apply _)) rfl)

omit [Fintype α] [Fintype Ω] in
theorem tensor_partial {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (e : {j // q j} ≃ {i // p i}) :
    partialIso (tensorEquiv (Ω := Ω) e) = partialIso e ⊗ₖ (1 : Matrix Ω Ω ℝ) := by
  ext ⟨j, a⟩ ⟨i, b⟩
  rw [partial_apply, kronecker_apply, partial_apply]
  by_cases hj : q j
  · by_cases he : (e ⟨j, hj⟩).val = i <;> by_cases hab : a = b <;>
      simp [tensorEquiv, Matrix.one_apply, hj, he, hab]
  · simp [hj]

/-- The diagonal level label on the ambient workspace. -/
def spectralLabel (i : Work size × Ω) : ℝ := MatrixClock.dyadic i.1.1.val

local instance tensorBranchSupportDecidable
    (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    DecidablePred (fun j : Work size × Ω => branchSupport hs s j.1) :=
  fun j => branchSupportDecidable hs s j.1

def spatialBranch (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    Matrix (Work size × Ω) (Work size × Ω) ℝ :=
  partialIso (tensorEquiv (branchEquiv hs s))

def spatialUnitary (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    Matrix (Work size × Ω) (Work size × Ω) ℝ :=
  (extend (tensorEquiv (branchEquiv hs s))).permMatrix ℝ

theorem spatialUnitary_gram (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    (spatialUnitary (Ω := Ω) hs s)ᵀ * spatialUnitary hs s = 1 := by
  rw [spatialUnitary, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem spatialBranch_eq (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    spatialBranch (Ω := Ω) hs s =
      spatialUnitary hs s * (1 - mask (fun i => i.1.1 = 0)) := by
  rw [one_sub_mask, spatialBranch, spatialUnitary, extend_mul_mask]

theorem spatialBranch_gram (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s t : Fin 2) :
    (spatialBranch (Ω := Ω) hs s)ᵀ * spatialBranch hs t =
      if s = t then 1 - mask (fun i => i.1.1 = 0) else 0 := by
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl, spatialBranch, partial_source_gram, one_sub_mask]
  · rw [ite_eq_right h]
    exact partial_orthogonal (tensorEquiv (branchEquiv hs s))
      (tensorEquiv (branchEquiv hs t)) (fun j => branch_disjoint hs h j.1)

theorem spatialBranch_cover (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) :
    spatialBranch (Ω := Ω) hs 0 * (spatialBranch hs 0)ᵀ +
      spatialBranch hs 1 * (spatialBranch hs 1)ᵀ - 1 =
      - mask (fun i => i.1.1 = Fin.last N) := by
  simp only [spatialBranch, partial_range_gram]
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases eq_or_ne (i, a) (j, b) with h | h
  · cases h
    have hc := branch_cover hs i
    have hd := branch_disjoint hs (by decide : (0 : Fin 2) ≠ 1) i
    by_cases h0 : branchSupport hs 0 i <;> by_cases h1 : branchSupport hs 1 i
    · exact (hd ⟨h0, h1⟩).elim
    · have hlast := hc.mp (Or.inl h0)
      simp [mask, h0, h1, hlast]
    · have hlast := hc.mp (Or.inr h1)
      simp [mask, h0, h1, hlast]
    · have hlast : i.1 = Fin.last N := by
        by_contra hn
        exact (hc.mpr hn).elim h0 h1
      simp [mask, h0, h1, hlast]
  · simp [mask, h]

theorem spatialBranch_shift (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (s : Fin 2) :
    diagonal spectralLabel * spatialBranch (Ω := Ω) hs s =
      (2 : ℝ) • (spatialBranch hs s * diagonal spectralLabel) := by
  unfold spatialBranch
  refine partial_diagonal_commutation _ _ _ _ ?_
  intro i
  have he := branch_equiv_level hs s ⟨i.val.1, i.property⟩
  change MatrixClock.dyadic i.val.1.1.val = 2 * MatrixClock.dyadic (branchEquiv hs s _).val.1.val
  rw [← he, MatrixClock.dyadic_succ]
  ring

theorem common_commutes_branch (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (B : Matrix Ω Ω ℝ) :
    (1 ⊗ₖ B) * spatialBranch hs s = spatialBranch hs s * (1 ⊗ₖ B) := by
  have h : spatialBranch (Ω := Ω) hs s =
      partialIso (branchEquiv hs s) ⊗ₖ (1 : Matrix Ω Ω ℝ) :=
    tensor_partial (Ω := Ω) (branchEquiv hs s)
  rw [h, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp

theorem spatialBranch_diagonal (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (a : (Work size × Ω) → ℝ) :
    spatialBranch hs s * diagonal a * (spatialBranch hs s)ᵀ =
      diagonal (fun j => if h : branchSupport hs s j.1 then
        a ((branchEquiv hs s ⟨j.1, h⟩).val, j.2) else 0) :=
  partial_diagonal (tensorEquiv (branchEquiv hs s)) a

/-- The raw positive clock variable provides twice the non-root spectral value. -/
def spatialSeed : Matrix (Work size × Ω) (Work size × Ω) ℝ :=
  diagonal (fun i => if i.1.1 = 0 then 0 else Real.sqrt (2 * spectralLabel i))

open scoped Matrix.Norms.L2Operator in
theorem spatialSeed_contract :
    ‖(spatialSeed : Matrix (Work size × Ω) (Work size × Ω) ℝ)‖ ≤ 1 := by
  rw [spatialSeed, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases h : i.1.1 = 0
  · simp [h]
  · have hi : i.1.1.val ≠ 0 := fun h' => h (Fin.ext h')
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hl : 2 * spectralLabel i = MatrixClock.dyadic n := by
      unfold spectralLabel
      rw [hn, MatrixClock.dyadic_succ]
      ring
    rw [ite_eq_right h, Real.norm_eq_abs, hl, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (MatrixClock.dyadic_le_one n)

theorem spatialSeed_clock :
    let Q : Matrix (Work size × Ω) (Work size × Ω) ℝ := mask (fun i => i.1.1 = 0)
    let S := 1 - Q
    Q + (1 / 2 : ℝ) • (S * (spatialSeedᵀ * spatialSeed) * S) = diagonal spectralLabel := by
  dsimp only
  rw [one_sub_mask, spatialSeed, diagonal_transpose]
  simp only [mask, diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
    by_cases hi : i.1.1 = 0
    · simp [hi, spectralLabel, MatrixClock.dyadic]
    · have ha : 0 ≤ 2 * spectralLabel i :=
        mul_nonneg (by norm_num) (MatrixClock.dyadic_pos _).le
      simp only [hi, not_false_eq_true, ite_false, ite_true, one_mul, mul_one, zero_add]
      rw [Real.mul_self_sqrt ha]
      ring
  · simp [hij]

end SpatialClock

end Networks.MatrixWitness
