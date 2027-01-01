import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The twelve elementary generators and their images modulo a prime. -/
namespace Capacity.SLGenerators

open Matrix.SpecialLinearGroup
open Matrix (SpecialLinearGroup)

abbrev SLZ := SpecialLinearGroup (Fin 3) ℤ

/-- An ordered pair of distinct indices and a choice of sign. -/
abbrev Label := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2} × Bool

def generator (R : Type) [CommRing R] (x : Label) : SpecialLinearGroup (Fin 3) R :=
  transvection x.1.property (if x.2 then 1 else -1)

def S : Finset SLZ := Finset.univ.image (generator ℤ)

theorem mem_S {s : SLZ} : s ∈ S ↔ ∃ x, generator ℤ x = s := by
  simp [S]

theorem transvection_mem_S {i j : Fin 3} (h : i ≠ j) : transvection h (1 : ℤ) ∈ S :=
  mem_S.mpr ⟨(⟨(i, j), h⟩, true), rfl⟩

theorem generator_injective (R : Type) [CommRing R] [Nontrivial R] (hr : (1 : R) ≠ -1) :
    Function.Injective (generator R) := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, b⟩ ⟨⟨⟨k, l⟩, hkl⟩, c⟩ he
  have he' := congrArg (fun m : SpecialLinearGroup (Fin 3) R => m.val i j) he
  simp only [generator, transvection_coe, Matrix.add_apply, Matrix.single_apply_same,
    Matrix.single_apply, add_right_inj] at he'
  by_cases hk : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := hk
    cases b <;> cases c <;> simp_all [Ne.symm hr]
  · simp only [ite_eq_right hk] at he'
    cases b <;> simp at he'

theorem card_S : S.card = 12 := by
  rw [S, Finset.card_image_of_injective _ (generator_injective ℤ (by decide))]
  decide

theorem inv_generator (x : Label) : (generator ℤ x)⁻¹ = generator ℤ (x.1, !x.2) := by
  rcases x with ⟨a, b⟩
  cases b <;> simp [generator, transvection_inv]

theorem inv_mem_S : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  obtain ⟨x, rfl⟩ := mem_S.mp hs
  exact mem_S.mpr ⟨_, (inv_generator x).symm⟩

theorem inv_ne_self : ∀ s ∈ S, s⁻¹ ≠ s := by
  intro s hs
  obtain ⟨x, rfl⟩ := mem_S.mp hs
  rw [inv_generator]
  intro he
  have hb := congrArg Prod.snd (generator_injective ℤ (by decide) he)
  simp at hb

/-- Entrywise reduction modulo p. -/
def reduce (p : ℕ) : SLZ →* SpecialLinearGroup (Fin 3) (ZMod p) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod p))

theorem reduce_generator (p : ℕ) (x : Label) :
    reduce p (generator ℤ x) = generator (ZMod p) x := by
  apply Subtype.ext
  rw [reduce, map_apply_coe, generator, generator, transvection_coe, transvection_coe,
    Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_single]
  cases hx : x.2 <;> simp

theorem reduce_injOn (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    Set.InjOn (reduce p) (S : Set SLZ) := by
  have h : (1 : ZMod p) ≠ -1 := by
    intro he
    have hz : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat, one_add_one_eq_two.symm, ← eq_neg_iff_add_eq_zero]
      exact he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    omega
  intro s hs t ht he
  obtain ⟨x, rfl⟩ := mem_S.mp hs
  obtain ⟨y, rfl⟩ := mem_S.mp ht
  rw [reduce_generator, reduce_generator] at he
  exact congrArg (generator ℤ) (generator_injective (ZMod p) h he)

section Diagonal

variable {ι F : Type*} [DecidableEq ι] [Fintype ι] [Field F]

theorem diag_four {i j : ι} (h : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n h a ha =
      transvection h (a - 1) * transvection h.symm 1 *
      transvection h (a⁻¹ - 1) * transvection h.symm (-a) := by
  refine SpecialLinearGroup.ext _ _ fun k l => ?_
  simp only [diag2n_coe, coe_mul, transvection_coe, Matrix.mul_add, Matrix.add_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm, mul_one, one_mul, zero_mul,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l; simp [h.symm]; field_simp; ring
    by_cases hl' : l = j
    · subst l; simp [h, h.symm]; field_simp; ring
    simp [h.symm, Ne.symm hl, Ne.symm hl']
  by_cases hk' : k = j
  · subst k
    by_cases hl : l = i
    · subst l; simp [h, h.symm]; field_simp; ring
    by_cases hl' : l = j
    · subst l; simp [h, h.symm]
    simp [h, Ne.symm hl, Ne.symm hl']
  simp [hk, hk', Ne.symm hk, Ne.symm hk']

end Diagonal

/-- In a prime field the positive elementary steps alone give all coefficients. -/
theorem transvection_mem_closure_image (p : ℕ) [Fact p.Prime] {i j : Fin 3} (h : i ≠ j)
    (a : ZMod p) : transvection h a ∈ Subgroup.closure (reduce p '' (S : Set SLZ)) := by
  let H := Subgroup.closure (reduce p '' (S : Set SLZ))
  have h1 : transvection h (1 : ZMod p) ∈ H := by
    refine Subgroup.subset_closure ⟨_, transvection_mem_S h, ?_⟩
    exact reduce_generator p (⟨(i, j), h⟩, true)
  have hn (n : ℕ) : transvection h (n : ZMod p) ∈ H := by
    induction n with
    | zero => rw [Nat.cast_zero, transvection_coeff_zero]; exact H.one_mem
    | succ n ih =>
      rw [Nat.cast_succ, transvection_add]
      exact H.mul_mem ih h1
  simpa only [ZMod.natCast_zmod_val] using hn a.val

theorem closure_image_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure (reduce p '' (S : Set SLZ)) = ⊤ := by
  let H := Subgroup.closure (reduce p '' (S : Set SLZ))
  apply top_unique
  intro M _
  refine diagonal_transvection_induction' (fun g => g ∈ H) M ?_
    (fun _ _ h a => transvection_mem_closure_image p h a) (fun _ _ => H.mul_mem)
  intro i j h c hc
  rw [diag_four h c hc]
  exact H.mul_mem (H.mul_mem (H.mul_mem (transvection_mem_closure_image p h _)
    (transvection_mem_closure_image p h.symm _)) (transvection_mem_closure_image p h _))
    (transvection_mem_closure_image p h.symm _)

/-- The subgroup generated by the twelve steps maps onto every prime quotient. -/
theorem reduce_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective ((reduce p).comp (Subgroup.closure (S : Set SLZ)).subtype) := by
  let H := Subgroup.closure (S : Set SLZ)
  have hle : Subgroup.closure (reduce p '' (S : Set SLZ)) ≤ H.map (reduce p) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s, hs, rfl⟩
    exact Subgroup.mem_map.mpr ⟨s, Subgroup.subset_closure hs, rfl⟩
  rw [closure_image_eq_top] at hle
  intro g
  obtain ⟨s, hs, he⟩ := Subgroup.mem_map.mp (hle (Subgroup.mem_top g))
  exact ⟨⟨s, hs⟩, he⟩

theorem reduce_surjective_full (p : ℕ) [Fact p.Prime] :
    Function.Surjective (reduce p) := by
  intro g
  obtain ⟨s, he⟩ := reduce_surjective p g
  exact ⟨s.val, he⟩

end Capacity.SLGenerators
