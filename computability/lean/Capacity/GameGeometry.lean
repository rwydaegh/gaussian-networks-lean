import Capacity.Mixing

/-! Uniform repetition actions and the signed objective used in the reduction. -/

noncomputable section
namespace Capacity

/-- An expanding doubly transitive action on a repetition register of size
at least eight times the number of sites. The number of generators and the
gap are uniform across sites and matrix dimensions. -/
structure Repetition (s n : ℕ) (κ : ℝ) where
  r : ℕ
  hr : 8 * n ≤ r
  G : Type
  [group : Group G]
  [finite : Fintype G]
  ρ : G →* Equiv.Perm (Fin r)
  S : Finset G
  card : S.card = s
  trans : ∀ a b, ∃ g, ρ g a = b
  pair : ∀ a b c d, a ≠ b → c ≠ d → ∃ g, ρ g a = c ∧ ρ g b = d
  gap : ∀ (I : Type) [Fintype I] (k : ℕ)
    (P : Matrix (I × Fin r × Fin k) (I × Fin r × Fin k) ℝ),
    κ * Register.frobeniusSq (P - Twirl.average ρ P) ≤
      ∑ g ∈ S, Register.frobeniusSq (P - Twirl.permute ρ g P)

attribute [instance] Repetition.group Repetition.finite

/-- The properties of the Walsh signs used in the register estimate. -/
structure RegisterSigns (I : Type) (r : ℕ) where
  w : I → Fin r → ℝ
  values : ∀ i a, w i a = 1 ∨ w i a = -1
  rows : ∀ i j, i ≠ j → r ≤ 4 * (Register.rowDisagreements (w i) (w j)).card
  off : ∀ i j, r * r ≤ 4 * (Register.offDisagreements (w i) (w j)).card

namespace Repetition

variable {s n : ℕ} {κ : ℝ} {I J : Type} [Fintype I] [Fintype J]

theorem signs_exist [Nonempty I] (R : Repetition s (Fintype.card I) κ) :
    Nonempty (RegisterSigns I R.r) := by
  have hn := Fintype.card_pos (α := I)
  have hr := R.hr
  obtain ⟨w, hw, hd, hf⟩ :=
    Register.exists_walsh_signs (Fintype.card I) R.r hr (by omega)
  let e := Fintype.equivFin I
  exact ⟨⟨fun i => w (e i), fun i => hw (e i),
    fun i j h => hd (e i) (e j) (e.injective.ne h),
    fun i j => hf (e i) (e j)⟩⟩

variable [DecidableEq I] (R : Repetition s n κ)

abbrev Mat (I : Type) (k : ℕ) :=
  Matrix (I × Fin R.r × Fin k) (I × Fin R.r × Fin k) ℝ

/-- The objective on an arbitrary projection, including the register penalty. -/
def objective (w : RegisterSigns I R.r) (a h : ℝ) (u : I → ℝ) (f : J → I ≃. I)
    (positive : J → Bool) {k : ℕ} (P : R.Mat I k) : ℝ :=
  Ties.objective a (Mixing.penalizedRegisterField h R.S.card u w.w) P
    (Mixing.penalizedRegisterCouplings R.ρ R.S w.w h f) (Mixing.penalizedSigns positive)

/-- For each projection the penalty dominates the cost of replacing it by
a repeated positive contraction. -/
theorem objective_le (w : RegisterSigns I R.r) (a h : ℝ) (u : I → ℝ)
    (f : J → I ≃. I) (positive : J → Bool) (hκ : 0 < κ)
    (hh : 2 * Fintype.card J * (1 + 3 / Real.sqrt κ) ^ 2 ≤ h ^ 2)
    (a₀ : Fin R.r) {k : ℕ} (P : R.Mat I k) (hP : Edge.IsProjection P) :
    ∃ D : I → I → Matrix (Fin k) (Fin k) ℝ,
      let X : R.Mat I k := Register.registerMatrix D
      X.PosSemidef ∧ (1 - X).PosSemidef ∧
        R.objective w a h u f positive P ≤
          Ties.objective a (Mixing.registerField u) X
            (fun j => Mixing.liftedCoupling (f j)) positive := by
  obtain ⟨D, hX, hXc, horth, hdist⟩ :=
    Register.block_distance R.ρ R.S a₀ R.trans R.pair w.w w.values
      (by simpa only [Fintype.card_fin] using w.rows)
      (by simpa only [Fintype.card_fin] using w.off)
      κ hκ P hP.1 hP.2 (R.gap I k P)
  exact ⟨D, hX, hXc, Mixing.register_penalized_objective_le R.ρ R.S w.w w.values
    a h _ u P D f positive hP hX horth hdist hh⟩

/-- A fixed integer penalty suffices whenever the number of colors and
the action gap are fixed. -/
theorem exists_weight (J : Type) [Fintype J] (κ : ℝ) :
    ∃ h : ℕ, 2 * Fintype.card J * (1 + 3 / Real.sqrt κ) ^ 2 ≤ (h : ℝ) ^ 2 := by
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * Fintype.card J * (1 + 3 / Real.sqrt κ) ^ 2)
  exact ⟨h, hh.le.trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) h)⟩

end Repetition
end Capacity
