import Capacity.Model
import Capacity.Tangent
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The physical matrices and the exact bridge to the score in reduction.tex.
The repeated matrices retain the time ordering of Channel.lift. -/
noncomputable section
namespace Capacity
open Matrix

namespace Channel

variable (H : Channel) (k : ℕ) (A B : Matrix (Fin H.d) (Fin H.d) ℚ)

theorem lift_one : H.lift k 1 = 1 := by
  ext i j
  obtain ⟨⟨a,u⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective i
  obtain ⟨⟨b,v⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective j
  rw [lift_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : u = v
  · by_cases hab : a = b <;> simp [h, hab]
  · simp [h]

theorem lift_add : H.lift k (A + B) = H.lift k A + H.lift k B := by
  ext i j
  rw [Matrix.add_apply]
  simp only [lift, of_apply]
  split <;> simp

theorem lift_sub : H.lift k (A - B) = H.lift k A - H.lift k B := by
  ext i j
  rw [Matrix.sub_apply]
  simp only [lift, of_apply]
  split <;> simp

theorem lift_smul (q : ℚ) : H.lift k (q • A) = (q : ℝ) • H.lift k A := by
  ext i j
  rw [Matrix.smul_apply]
  simp only [lift, of_apply]
  split <;> simp

theorem lift_trace : (H.lift k A).trace = k * (A.trace : ℝ) := by
  rw [trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [trace, Finset.mul_sum]

end Channel

namespace Physical
variable {d : ℕ}

/-- The four rational links from equation (links), with t = s^12. -/
abbrev channel (s ξ : ℚ) (A B R : Matrix (Fin d) (Fin d) ℚ) : Channel where
  d := d
  h11 := 1
  h12 := s ^ 6 • (1 + ξ • A)
  h21 := (1 - 3 * s ^ 12 / 4) • (1 : Matrix (Fin d) (Fin d) ℚ)
  h22 := 1 - (s ^ 12 / 2) • (ξ ^ 2 • (s • B + s ^ 2 • R))

theorem links (s ξ : ℚ) (A B R : Matrix (Fin d) (Fin d) ℚ) (k : ℕ) :
    let H := channel s ξ A B R
    let D := 1 + (ξ : ℝ) • H.lift k A
    let F := (ξ : ℝ) ^ 2 • ((s : ℝ) • H.lift k B + (s : ℝ) ^ 2 • H.lift k R)
    H.lift k H.h11 = 1 ∧ H.lift k H.h12 = (s : ℝ) ^ 6 • D ∧
    H.lift k H.h21 = (1 - 3 * (s : ℝ) ^ 12 / 4) • (1 : Matrix (Fin (d*k)) (Fin (d*k)) ℝ) ∧
    H.lift k H.h22 = 1 - ((s : ℝ) ^ 12 / 2) • F := by
  dsimp only [channel]
  refine ⟨Channel.lift_one _ _, ?_, ?_, ?_⟩
  · rw [Channel.lift_smul, Channel.lift_add, Channel.lift_one, Channel.lift_smul, Rat.cast_pow]
  · rw [Channel.lift_smul, Channel.lift_one]
    norm_cast
  · rw [Channel.lift_sub, Channel.lift_one, Channel.lift_smul, Channel.lift_smul,
      Channel.lift_add, Channel.lift_smul, Channel.lift_smul]
    norm_cast

open Tangent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev score (s : ℝ) (A B R P : Matrix ι ι ℝ) : ℝ :=
  Tangent.objective A B R P s

/-- Equation (bridge) before substituting the trace of the repeated R. -/
theorem bridge (s ξ : ℝ) (A B R P : Matrix ι ι ℝ)
    (hp : P * P = P) (hb : B.trace = 0) :
    let D := 1 + ξ • A
    let F := ξ ^ 2 • (s • B + s ^ 2 • R)
    (F * (P - 1)).trace - frobSq (P * D * (1 - P)) =
      ξ ^ 2 * (score s A B R P - s ^ 2 * R.trace) := by
  dsimp only
  have hD : P * (1 + ξ • A) * (1 - P) = ξ • (P * A * (1 - P)) := by
    rw [mul_add, mul_one, add_mul, mul_sub P 1 P, mul_one, hp,
        sub_self, zero_add, mul_smul_comm, smul_mul_assoc]
  rw [hD]
  simp only [score, Tangent.objective, frobSq, transpose_smul, smul_mul_assoc, mul_smul_comm, add_mul,
    mul_sub _ P 1, mul_one, trace_smul, trace_add, trace_sub, hb, smul_eq_mul]
  ring

/-- Equation (bridge) for any word length, with ρ = tr(R) / m. -/
theorem bridge_lift (H : Channel) (k m : ℕ) (s ξ : ℚ)
    (A B R : Matrix (Fin H.d) (Fin H.d) ℚ)
    (P : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ)
    (hm : 0 < m) (hp : P * P = P) (hb : B.trace = 0) :
    let D := H.lift k (1 + ξ • A)
    let F := H.lift k (ξ ^ 2 • (s • B + s ^ 2 • R))
    let ρ := (R.trace : ℝ) / m
    (F * (P - 1)).trace - frobSq (P * D * (1 - P)) =
      (ξ : ℝ) ^ 2 * (score s (H.lift k A) (H.lift k B) (H.lift k R) P -
        (s : ℝ) ^ 2 * m * k * ρ) := by
  have hb' : (H.lift k B).trace = 0 := by rw [H.lift_trace, hb]; simp
  dsimp only
  rw [H.lift_add, H.lift_one, H.lift_smul, H.lift_smul, H.lift_add, H.lift_smul,
    H.lift_smul, Rat.cast_pow, Rat.cast_pow, bridge _ _ _ _ _ _ hp hb', H.lift_trace]
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

end Physical
end Capacity
