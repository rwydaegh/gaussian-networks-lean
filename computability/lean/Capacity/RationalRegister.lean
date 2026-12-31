import Capacity.Mixing
import Capacity.EncodeBlocks
import Mathlib.Data.Int.Interval

/-! Rational fields and couplings for the penalized register. -/

namespace Capacity.RegisterCode

open Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {I A G J : Type*} {m : ℕ}

private def fieldValue (h s : ℕ) (u : ℚ) (positive : Bool) : ℚ :=
  u - 2 * h ^ 2 * s - 8 * h ^ 2 * (if positive then 1 else 0)

/-- The rational diagonal field on the enumerated register. -/
def field (e : I × A ≃ Fin m) (h s : ℕ) (u : I → ℤ) (w : I → A → ℝ) :
    Matrix (Fin m) (Fin m) ℚ :=
  diagonal fun x => fieldValue h s (u (e.symm x).1)
    (decide (w (e.symm x).1 (e.symm x).2 = 1))

theorem field_apply (e : I × A ≃ Fin m) (h s : ℕ) (u : I → ℤ) (w : I → A → ℝ)
    (x y : Fin m) :
    field e h s u w x y = if x = y then
      (u (e.symm x).1 : ℚ) - 2 * h ^ 2 * s -
        8 * h ^ 2 * (if w (e.symm x).1 (e.symm x).2 = 1 then 1 else 0)
      else 0 := by
  by_cases hxy : x = y
  · subst y
    simp [field, fieldValue]
  · simp [field, hxy]

theorem U_diag (e : I × A ≃ Fin m) (h s : ℕ) (u : I → ℤ) (w : I → A → ℝ)
    (x y : Fin m) (hxy : x ≠ y) : field e h s u w x y = 0 := by
  simp [field_apply, hxy]

private theorem liftOption_eq_some (e : I × A ≃ Fin m) (o : Option I) (a : A) (y : Fin m) :
    o.map (fun i => e (i, a)) = some y ↔
      o = some (e.symm y).1 ∧ a = (e.symm y).2 := by
  cases o <;> simp [← e.eq_symm_apply, Prod.ext_iff]

private def liftPartial (e : I × A ≃ Fin m) (f : I ≃. I) : Fin m ≃. Fin m where
  toFun x := (f (e.symm x).1).map fun i => e (i, (e.symm x).2)
  invFun x := (f.symm (e.symm x).1).map fun i => e (i, (e.symm x).2)
  inv x y := by
    rw [liftOption_eq_some, liftOption_eq_some, f.eq_some_iff, eq_comm (a := (e.symm y).2)]

private def repetition (e : I × A ≃ Fin m) (p : Equiv.Perm A) : Equiv.Perm (Fin m) :=
  (e.symm.trans (Equiv.prodCongr (Equiv.refl I) p)).trans e

variable [Group G]

private def couplingPartial (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (f : J → I ≃. I) : J ⊕ (S ⊕ Unit) → Fin m ≃. Fin m
  | .inl j => liftPartial e (f j)
  | .inr (.inl g) => (repetition e (ρ g)).toPEquiv
  | .inr (.inr _) => PEquiv.ofSet {x | w (e.symm x).1 (e.symm x).2 = 1}

private def couplingWeight (h : ℕ) (S : Finset G) : J ⊕ (S ⊕ Unit) → ℚ
  | .inl _ => 1
  | .inr (.inl _) => h
  | .inr (.inr _) => 2 * h

/-- Rational scaled partial permutations for the original edges and the register penalties. -/
def couplings (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J ⊕ (S ⊕ Unit)) :
    Matrix (Fin m) (Fin m) ℚ :=
  couplingWeight h S j • (couplingPartial e ρ S w f j).toMatrix

private theorem couplings_apply (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A)
    (S : Finset G) (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I)
    (j : J ⊕ (S ⊕ Unit)) (x y : Fin m) :
    couplings e ρ S w h f j x y =
      if couplingPartial e ρ S w f j x = some y then couplingWeight h S j else 0 := by
  simp [couplings, Option.mem_def, mul_ite]

theorem couplings_apply_inl (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J) (x y : Fin m) :
    couplings e ρ S w h f (.inl j) x y =
      if f j (e.symm x).1 = some (e.symm y).1 ∧ (e.symm x).2 = (e.symm y).2 then 1 else 0 := by
  rw [couplings_apply]
  simp only [couplingPartial, couplingWeight]
  change (if (f j (e.symm x).1).map (fun i => e (i, (e.symm x).2)) = some y
     then 1 else 0) = _
  simp only [liftOption_eq_some]

theorem couplings_apply_inr_inl (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (g : S) (x y : Fin m) :
    couplings e ρ S w h f (.inr (.inl g)) x y =
      if (e.symm x).1 = (e.symm y).1 ∧ ρ g (e.symm x).2 = (e.symm y).2 then (h : ℚ)
      else 0 := by
  simp [couplings_apply, couplingPartial, couplingWeight, repetition,
    ← e.eq_symm_apply, Prod.ext_iff]

theorem couplings_apply_inr_inr (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (t : Unit) (x y : Fin m) :
    couplings e ρ S w h f (.inr (.inr t)) x y =
      if x = y ∧ w (e.symm x).1 (e.symm x).2 = 1 then 2 * (h : ℚ) else 0 := by
  by_cases hxy : x = y
  · subst y
    by_cases hw : w (e.symm x).1 (e.symm x).2 = 1 <;>
      simp [couplings, couplingWeight, couplingPartial, hw]
  · simp [couplings, couplingWeight, couplingPartial, hxy, Ne.symm hxy]

/-- Possible rational field entries for site values between `1 - 2 * D` and `1`. -/
def uValues (D h s : ℕ) : Finset ℚ :=
  insert 0 ((Finset.Icc (1 - 2 * (D : ℤ)) 1 ×ˢ (Finset.univ : Finset Bool)).image
    fun b => fieldValue h s (b.1 : ℚ) b.2)

/-- The original coupling weight, both penalty weights, and zero. -/
def mValues (h : ℕ) : Finset ℚ := {0, 1, (h : ℚ), 2 * (h : ℚ)}

theorem uEntries (e : I × A ≃ Fin m) (h s : ℕ) (u : I → ℤ) (w : I → A → ℝ)
    (D : ℕ) (hu : ∀ i, 1 - 2 * (D : ℤ) ≤ u i ∧ u i ≤ 1) (x y : Fin m) :
    field e h s u w x y ∈ uValues D h s := by
  by_cases hxy : x = y
  · subst y
    rw [field, diagonal_apply_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(u (e.symm x).1, decide (w (e.symm x).1 (e.symm x).2 = 1)),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hu (e.symm x).1), Finset.mem_univ _⟩, rfl⟩)
  · rw [U_diag e h s u w x y hxy]
    exact Finset.mem_insert_self _ _

theorem mEntries (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J ⊕ (S ⊕ Unit)) (x y : Fin m) :
    couplings e ρ S w h f j x y ∈ mValues h := by
  rw [couplings_apply]
  split
  · rcases j with j | (g | t) <;> simp [couplingWeight, mValues]
  · simp [mValues]

theorem M_partial (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J ⊕ (S ⊕ Unit)) :
    EncodeBlocks.PartialPermutation (couplings e ρ S w h f j) := by
  let p := couplingPartial e ρ S w f j
  have support (x y : Fin m) (hn : couplings e ρ S w h f j x y ≠ 0) : p x = some y := by
    by_contra hxy
    exact hn (by rw [couplings_apply, ite_eq_right hxy])
  constructor
  · intro x y z hy hz
    exact Option.some.inj ((support x y hy).symm.trans (support x z hz))
  · intro x y z hy hz
    exact Option.some.inj ((p.eq_some_iff.mpr (support y x hy)).symm.trans
      (p.eq_some_iff.mpr (support z x hz)))

theorem M_nonneg (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J ⊕ (S ⊕ Unit)) (x y : Fin m) :
    0 ≤ couplings e ρ S w h f j x y := by
  have hw : 0 ≤ couplingWeight h S j := by
    rcases j with j | (g | t) <;> simp [couplingWeight]
  rw [couplings_apply]
  split <;> simp [hw]

theorem M_bound (e : I × A ≃ Fin m) (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℕ) (f : J → I ≃. I) (j : J ⊕ (S ⊕ Unit)) :
    ‖(Rat.castHom ℝ).mapMatrix (couplings e ρ S w h f j)‖ ≤ max 1 (2 * (h : ℝ)) := by
  let p := couplingPartial e ρ S w f j
  let weight := couplingWeight h S j
  have he : (Rat.castHom ℝ).mapMatrix (couplings e ρ S w h f j) =
      (weight : ℝ) • (p.toMatrix : Matrix (Fin m) (Fin m) ℝ) := by
    ext x y
    change (↑(couplings e ρ S w h f j x y) : ℝ) = _
    rw [couplings_apply]
    by_cases hxy : p x = some y <;> simp [p, weight, hxy, Option.mem_def]
  have hw : 0 ≤ (weight : ℝ) := by
    rcases j with j | (g | t) <;> simp [weight, couplingWeight]
  rw [he, norm_smul, Real.norm_of_nonneg hw]
  refine (mul_le_of_le_one_right hw (Mixing.partialMatrix_norm_le p)).trans ?_
  rcases j with j | (g | t)
  · simp [weight, couplingWeight]
  · exact (show (h : ℝ) ≤ 2 * h by linarith [Nat.cast_nonneg (α := ℝ) h]).trans (le_max_right _ _)
  · simp [weight, couplingWeight]

end
end Capacity.RegisterCode
