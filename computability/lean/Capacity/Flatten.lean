import Capacity.RationalRegister
import Capacity.EncodeSites

/-! Transport of the penalized register objective to rational coefficient arrays. -/

namespace Capacity.Flatten

open Matrix

noncomputable section

/-- Flatten the site and repetition coordinates while preserving time. -/
def index {I A : Type*} {m : ℕ} (e : I × A ≃ Fin m) (k : ℕ) :
    I × A × Fin k ≃ Fin m × Fin k :=
  (Equiv.prodAssoc I A (Fin k)).symm.trans (Equiv.prodCongr e (Equiv.refl _))

@[simp] theorem index_apply {I A : Type*} {m k : ℕ} (e : I × A ≃ Fin m)
    (i : I) (a : A) (t : Fin k) : index e k (i, a, t) = (e (i, a), t) :=
  rfl

@[simp] theorem index_symm_apply {I A : Type*} {m k : ℕ} (e : I × A ≃ Fin m)
    (i : I) (a : A) (t : Fin k) : (index e k).symm (e (i, a), t) = (i, a, t) := by
  rw [← index_apply]
  exact Equiv.symm_apply_apply _ _

/-- Apply the same change of coordinates to rows and columns. -/
def reindexMatrix {L N R : Type*} (e : L ≃ N) (P : Matrix L L R) : Matrix N N R :=
  P.submatrix e.symm e.symm

@[simp] theorem reindexMatrix_apply {L N R : Type*} (e : L ≃ N)
    (P : Matrix L L R) (i j : N) : reindexMatrix e P i j = P (e.symm i) (e.symm j) :=
  rfl

@[simp] theorem reindexMatrix_symm {L N R : Type*} (e : L ≃ N) (P : Matrix L L R) :
    reindexMatrix e.symm (reindexMatrix e P) = P := by
  ext i j
  simp

@[simp] theorem reindexMatrix_symm_right {L N R : Type*} (e : L ≃ N)
    (P : Matrix N N R) : reindexMatrix e (reindexMatrix e.symm P) = P :=
  reindexMatrix_symm e.symm P

private theorem reindex_mul {L N : Type*} [Fintype L] [Fintype N]
    (e : L ≃ N) (P Q : Matrix L L ℝ) :
    reindexMatrix e P * reindexMatrix e Q = reindexMatrix e (P * Q) :=
  Matrix.submatrix_mul_equiv P Q e.symm e.symm e.symm

private theorem reindex_transpose {L N : Type*} (e : L ≃ N) (P : Matrix L L ℝ) :
    (reindexMatrix e P)ᵀ = reindexMatrix e Pᵀ :=
  rfl

theorem isProjection_reindex {L N : Type*} [Fintype L] [Fintype N]
    (e : L ≃ N) (P : Matrix L L ℝ) :
    Edge.IsProjection (reindexMatrix e P) ↔ Edge.IsProjection P := by
  have inj : Function.Injective (reindexMatrix (R := ℝ) e) := by
    intro X Y h
    simpa using congrArg (reindexMatrix e.symm) h
  simp only [Edge.IsProjection, reindex_mul, reindex_transpose, inj.eq_iff]

private theorem tau_reindex {L N : Type*} [Fintype L] [Fintype N]
    (e : L ≃ N) (P : Matrix L L ℝ) : Edge.tau (reindexMatrix e P) = Edge.tau P := by
  unfold Edge.tau
  rw [← Fintype.card_congr e]
  congr 1
  exact e.symm.sum_comp (fun i => P i i)

theorem objective_reindex {L N J Q : Type*} [Fintype L] [Fintype N]
    [Fintype J] [Fintype Q] (e : L ≃ N) (eJ : J ≃ Q)
    (a : ℝ) (U P : Matrix L L ℝ) (M : J → Matrix L L ℝ) (positive : J → Bool) :
    Ties.objective a (reindexMatrix e U) (reindexMatrix e P)
      (fun j => reindexMatrix e (M (eJ.symm j))) (positive ∘ eJ.symm) =
    Ties.objective a U P M positive := by
  simp only [Ties.objective, reindex_mul, reindex_transpose, tau_reindex, Function.comp_apply]
  congr 1
  exact eJ.symm.sum_comp (fun j => 2 * Ties.sign (positive j) *
    Edge.tau (P * M j * P * (M j)ᵀ))


section Register

variable {I A G J : Type*} [Fintype I] [Fintype A] [Fintype J]
  [DecidableEq I] [DecidableEq A] [Group G] {m q : ℕ}

local notation "Mat" k => Matrix (I × A × Fin k) (I × A × Fin k) ℝ

omit [Fintype I] [Fintype A] in
theorem register_field (e : I × A ≃ Fin m) (k h s : ℕ) (u : I → ℤ) (w : I → A → ℝ)
    (hw : ∀ i a, w i a = 1 ∨ w i a = -1) :
    reindexMatrix (index e k) (Mixing.penalizedRegisterField (h : ℝ) s
      (fun i => (u i : ℝ)) w) = EncodeSites.replicate m k (RegisterCode.field e h s u w) := by
  ext p q
  obtain ⟨⟨i, a, x⟩, rfl⟩ := (index e k).surjective p
  obtain ⟨⟨j, b, y⟩, rfl⟩ := (index e k).surjective q
  simp only [reindexMatrix_apply, index_apply, index_symm_apply,
    EncodeSites.repeat_apply, RegisterCode.field_apply, Equiv.symm_apply_apply]
  simp only [Mixing.penalizedRegisterField, Mixing.registerField_eq_diagonal,
    Mixing.signProjection, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, smul_eq_mul, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hab : a = b <;> by_cases hxy : x = y
  · subst j
    subst b
    subst y
    rcases hw i a with hwa | hwa <;> norm_num [hwa]
  all_goals simp [hij, hab, hxy]

omit [Fintype I] [Fintype A] [Fintype J] in
theorem register_coupling (e : I × A ≃ Fin m) (k : ℕ) (ρ : G →* Equiv.Perm A)
    (S : Finset G) (w : I → A → ℝ) (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (h : ℕ) (f : J → I ≃. I) (t : J ⊕ (S ⊕ Unit)) :
    reindexMatrix (index e k) (Mixing.penalizedRegisterCouplings ρ S w (h : ℝ) f t) =
      EncodeSites.replicate m k (RegisterCode.couplings e ρ S w h f t) := by
  ext p q
  obtain ⟨⟨i, a, x⟩, rfl⟩ := (index e k).surjective p
  obtain ⟨⟨j, b, y⟩, rfl⟩ := (index e k).surjective q
  simp only [reindexMatrix_apply, index_apply, index_symm_apply,
    EncodeSites.repeat_apply]
  rcases t with t | (g | t)
  · simp only [Mixing.penalizedRegisterCouplings, Mixing.penalizedCouplings,
      Sum.elim_inl, Mixing.liftedCoupling_apply, RegisterCode.couplings_apply_inl,
      Equiv.symm_apply_apply, Prod.mk.injEq]
    by_cases hxy : x = y <;> by_cases hab : a = b <;>
      by_cases hsite : f t i = some j <;> simp [hxy, hab, hsite]
  · simp only [Mixing.penalizedRegisterCouplings, Mixing.penalizedCouplings,
      Sum.elim_inl, Sum.elim_inr, Mixing.repetitionCoupling, Matrix.smul_apply,
      PEquiv.toMatrix_apply, Option.mem_def, Equiv.toPEquiv_apply, Twirl.repetitionPerm,
      Equiv.prodCongr_apply, Prod.map_apply, Option.some.injEq, Prod.mk.injEq,
      RegisterCode.couplings_apply_inr_inl, Equiv.symm_apply_apply, smul_eq_mul]
    by_cases hxy : x = y <;> by_cases hij : i = j <;>
      by_cases hab : ρ g a = b <;> simp [hxy, hij, hab]
  · simp only [Mixing.penalizedRegisterCouplings, Mixing.penalizedCouplings, Sum.elim_inr,
      Mixing.signProjection, Matrix.smul_apply, Matrix.diagonal_apply, Prod.mk.injEq,
      RegisterCode.couplings_apply_inr_inr, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, smul_eq_mul]
    by_cases hxy : x = y <;> by_cases hij : i = j <;> by_cases hab : a = b
    · subst j
      subst b
      subst y
      rcases hw i a with hwa | hwa <;> norm_num [hwa]
    all_goals simp [hxy, hij, hab]

/-- At each time length, the rational coefficient arrays have the same normalized
objective as the penalized register. -/
theorem register_objective (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A)
    (S : Finset G) (eJ : J ⊕ (S ⊕ Unit) ≃ Fin q) (w : I → A → ℝ)
    (hw : ∀ i a, w i a = 1 ∨ w i a = -1) (h : ℕ) (u : I → ℤ) (f : J → I ≃. I)
    (positive : J → Bool) (k : ℕ) (a : ℝ) (P : Mat k) :
    Ties.objective a (EncodeSites.replicate m k (RegisterCode.field e h S.card u w))
      (reindexMatrix (index e k) P)
      (fun j => EncodeSites.replicate m k (RegisterCode.couplings e ρ S w h f (eJ.symm j)))
      (Mixing.penalizedSigns positive ∘ eJ.symm) =
    Ties.objective a (Mixing.penalizedRegisterField (h : ℝ) S.card (fun i => (u i : ℝ)) w)
      P (Mixing.penalizedRegisterCouplings ρ S w (h : ℝ) f) (Mixing.penalizedSigns positive) := by
  simpa only [register_field e k h S.card u w hw, register_coupling e k ρ S w hw h f] using
    objective_reindex (index e k) eJ a
      (Mixing.penalizedRegisterField (h : ℝ) S.card (fun i => (u i : ℝ)) w) P
      (Mixing.penalizedRegisterCouplings ρ S w (h : ℝ) f) (Mixing.penalizedSigns positive)

end Register

end

end Capacity.Flatten
