import Networks.MatrixClock
import Mathlib.Tactic.Module

/-! Recover the error of a printed polynomial on an entire clock level from the
error at its reset marker. Norms are unnormalized throughout. -/

noncomputable section
namespace Networks.MatrixSweep

open Networks.MatrixClock
open scoped Matrix Matrix.Norms.Frobenius
variable {N : ℕ}

def shift (U X : Mat N) : ℕ → Mat N
  | 0 => X
  | t + 1 => Uᵀ * shift U X t * U

theorem shift_contract {U X : Mat N} (hU : Contraction U) (hX : Contraction X)
    (t : ℕ) : Contraction (shift U X t) := by
  induction t with
  | zero => exact hX
  | succ t ih => exact (hU.transpose.mul ih).mul hU

/-- A translated one-step residual has the same upper bound. -/
theorem translated_clock {U K H : Mat N} {a e : ℝ} (hU : Contraction U)
    (hi : Uᵀ * U = 1) (hc : ‖Uᵀ * K * U - K - a • (1 : Mat N) + H‖ ≤ e)
    (t : ℕ) :
    ‖shift U K (t+1) - shift U K t - a • (1 : Mat N) + shift U H t‖ ≤ e := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    let D := shift U K (t+1) - shift U K t - a • (1 : Mat N) + shift U H t
    have h : ‖Uᵀ * D * U‖ ≤ e := (mul_right_le hU _).trans ((mul_left_le hU.transpose _).trans ih)
    have heq : Uᵀ * D * U = shift U K (t+1+1) - shift U K (t+1) -
        a • (1 : Mat N) + shift U H (t+1) := by
      unfold D
      rw [mul_add, mul_sub, mul_sub, add_mul, sub_mul, sub_mul,
        mul_smul_comm, mul_one, smul_mul_assoc, hi]
      rfl
    rwa [heq] at h

theorem translated_marker {U H f : Mat N} {c : ℝ} (hU : Contraction U)
    (hH : Contraction H) (hcomm : ‖f * Uᵀ - Uᵀ * f‖ ≤ c) (t : ℕ) :
    ‖f * shift U H t‖ ≤ ‖f * H‖ + t * c := by
  induction t with
  | zero => simp [shift]
  | succ t ih =>
    have heq : f * shift U H (t+1) =
        (f * Uᵀ - Uᵀ * f) * shift U H t * U + Uᵀ * (f * shift U H t) * U := by
      rw [shift, sub_mul, sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [heq]
    have h₁ := (mul_right_le hU ((f * Uᵀ - Uᵀ * f) * shift U H t)).trans
      ((mul_right_le (shift_contract hU hH t) _).trans hcomm)
    have h₂ := (mul_right_le hU (Uᵀ * (f * shift U H t))).trans
      ((mul_left_le hU.transpose _).trans ih)
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [Nat.cast_succ]
    linarith

/-- The clock telescopes after multiplication by f. The marker error only
enters through the original marker, and the commutator is paid at most
quadratically often. -/
theorem telescope {U K H f : Mat N} {a e : ℝ} (hU : Contraction U)
    (hi : Uᵀ * U = 1) (hH : Contraction H)
    (hc : ‖Uᵀ * K * U - K - a • (1 : Mat N) + H‖ ≤ e)
    (t : ℕ) :
    ‖f * (shift U K t - K - ((t : ℝ) * a) • (1 : Mat N))‖ ≤
      t * (opNorm f * e + ‖f * H‖ + t * ‖f * Uᵀ - Uᵀ * f‖) := by
  induction t with
  | zero => simp [shift]
  | succ t ih =>
    let E := shift U K (t+1) - shift U K t - a • (1 : Mat N) + shift U H t
    let D := shift U K t - K - ((t : ℝ) * a) • (1 : Mat N)
    have h₁ : ‖f * E‖ ≤ opNorm f * e := (frobenius_mul_left _ _).trans
      (mul_le_mul_of_nonneg_left (translated_clock hU hi hc t) (opNorm_nonneg f))
    have h₂ := translated_marker (f := f) hU hH le_rfl t
    have heq : shift U K (t+1) - K - (((t+1 : ℕ) : ℝ) * a) • (1 : Mat N) =
        D + E - shift U H t := by
      simp only [D, E, Nat.cast_succ, add_mul, one_mul, add_smul]
      abel
    rw [heq, mul_sub, mul_add]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add ih h₁) h₂).trans ?_))
    rw [Nat.cast_succ]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (norm_nonneg (f * Uᵀ - Uᵀ * f))
    nlinarith only [hn, norm_nonneg (f * Uᵀ - Uᵀ * f)]

/-- Whole-level estimate for a printed row. The time counter may be
approximate, and no orthogonality assumption on its marker translates is used. -/
theorem whole_level {U K H f : Mat N} {T : ℕ} {e : ℝ} (hT : 0 < T)
    (hU : Contraction U) (hi : Uᵀ * U = 1) (hK : Contraction K) (hH : Contraction H)
    (hc : ‖Uᵀ * K * U - K - (T : ℝ)⁻¹ • (1 : Mat N) + H‖ ≤ e) :
    ‖f‖ ≤ 2 * T * (opNorm f * e + ‖f * H‖ + 4 * T * ‖f * Uᵀ - Uᵀ * f‖) := by
  have ht := telescope (f := f) hU hi hH hc (4*T)
  have ht' : (T : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc (4 : ℝ) (T : ℝ) (T : ℝ)⁻¹,
    mul_inv_cancel₀ ht', mul_one] at ht
  let L := shift U K (4*T)
  have h₁ : ‖f * (L - K)‖ ≤ 2 * ‖f‖ := by
    rw [mul_sub]
    refine (norm_sub_le _ _).trans ((add_le_add
      (mul_right_le (shift_contract hU hK (4*T)) _) (mul_right_le hK _)).trans ?_)
    exact (two_mul _).symm.le
  have heq : (4 : ℝ) • f = f * (L - K) - f * (L - K - (4 : ℝ) • (1 : Mat N)) := by
    rw [mul_sub f (L - K), mul_smul_comm, mul_one, sub_sub_cancel]
  have h₂ : ‖(4 : ℝ) • f‖ ≤ _ := heq ▸ (norm_sub_le _ _).trans (add_le_add h₁ ht)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h₂
  linarith

end Networks.MatrixSweep

#print axioms Networks.MatrixSweep.whole_level
