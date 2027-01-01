import Networks.MatrixSeed
import Capacity.ComplexGames

/-! Complex evaluation and soundness for signed seed lists with external bit pins. -/

namespace Networks.SeedComplex

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Capacity.ComplexGames (realify realify_conjTranspose trace_realify)
open Networks.MatrixSeed (ListOfRows)

noncomputable section

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

variable {m N : ℕ} {ι : Type*}

def IsProjection (A : Mat N) : Prop := A.IsHermitian ∧ A * A = A

/-- The first letter is the rightmost matrix factor. -/
def word (Z : ι → Mat N) : List ι → Mat N
  | [] => 1
  | l :: ls => word Z ls * Z l

/-- Each signed term contributes once for each occurrence in the list. -/
def eval (Z : ι → Mat N) : List (Bool × List ι) → Mat N
  | [] => 0
  | term :: terms => (if term.1 then -word Z term.2 else word Z term.2) + eval Z terms

def pin (s : ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N) (i : Fin m) : Mat N :=
  Z (Fin.castLE s.slots i) - (if x i then 1 else 0)

def loss (s : ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N) : ℝ :=
  (s.rows.map fun row => ‖eval Z row‖ ^ 2).sum + ∑ i, ‖pin s x Z i‖ ^ 2

def ComplexGap (s : ListOfRows m) (x : Fin m → Bool) (P : ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ Z : Fin s.L → Mat N, (∀ i, IsProjection (Z i)) →
    (N : ℝ) ≤ P ^ 2 * loss s x Z

/-- The Frobenius norm divided by the square root of the matrix dimension. -/
def normalizedNorm (A : Mat N) : ℝ := ‖A‖ / Real.sqrt (N : ℝ)

theorem realify_word (Z : ι → Mat N) (ls : List ι) :
    realify N (word Z ls) = MatrixPrintWords.word (fun i => realify N (Z i)) ls := by
  induction ls with
  | nil => simp [word, MatrixPrintWords.word]
  | cons l ls ih => simp [word, MatrixPrintWords.word, ih]

theorem realify_eval (Z : ι → Mat N) (row : List (Bool × List ι)) :
    realify N (eval Z row) = MatrixPrintWords.eval (fun i => realify N (Z i)) row := by
  induction row with
  | nil => simp [eval, MatrixPrintWords.eval]
  | cons term terms ih =>
    obtain ⟨b, ls⟩ := term
    cases b <;> simp [eval, MatrixPrintWords.eval, MatrixPrintWords.signed, realify_word, ih]

theorem realify_pin (s : ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N) (i : Fin m) :
    realify N (pin s x Z i) = realify N (Z (Fin.castLE s.slots i)) - (if x i then 1 else 0) := by
  cases h : x i <;> simp [pin, h]

private theorem real_frobenius_sq {K : Type*} [Fintype K] (A : Matrix K K ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

private theorem complex_frobenius_sq (A : Mat N) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Complex.re_sum, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.sq_norm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  · positivity

/-- The change in the squared norm equals the change in dimension. -/
theorem realify_norm_sq (A : Mat N) : ‖realify N A‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
  rw [real_frobenius_sq, ← realify_conjTranspose, ← map_mul, trace_realify, complex_frobenius_sq]

/-- Realification doubles the unnormalized loss, counting every row and pin. -/
theorem realify_loss (s : ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N) :
    s.loss x (fun i => realify N (Z i)) = 2 * loss s x Z := by
  unfold MatrixSeed.ListOfRows.loss loss
  simp only [← realify_eval, ← realify_pin, realify_norm_sq, List.sum_map_mul_left, ← Finset.mul_sum]
  ring

/-- The real total gap transfers to complex projections with the same price. -/
theorem complexGap_of_gap {s : ListOfRows m} {x : Fin m → Bool} {P : ℝ}
    (h : s.Gap x P) : ComplexGap s x P := by
  intro N hN Z hZ
  have hr := h (N + N) (Nat.add_pos_left hN N) (fun i => realify N (Z i)) (by
    intro i
    refine ⟨?_, ?_⟩
    · rw [← realify_conjTranspose, (hZ i).1.eq]
    · rw [← map_mul, (hZ i).2])
  rw [realify_loss, Nat.cast_add] at hr
  linarith only [hr]

private theorem norm_sq_le_of_normalized_le (hN : 0 < N) (A : Mat N) {t : ℝ}
    (h : normalizedNorm A ≤ t) : ‖A‖ ^ 2 ≤ t ^ 2 * (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hr := (div_le_iff₀ (Real.sqrt_pos.2 hN')).mp h
  have hs := (sq_le_sq₀ (norm_nonneg A) ((norm_nonneg A).trans hr)).mpr hr
  rwa [mul_pow, Real.sq_sqrt hN'.le] at hs

/-- A price and size majorant yields a single normalized row or pin violation. -/
theorem exists_normalized_violation {s : ListOfRows m} {x : Fin m → Bool} {P A : ℝ}
    (h : ComplexGap s x P) (hA : 1 ≤ A) (hP : |P| ≤ A) (hsize : (s.size : ℝ) ≤ A)
    (hN : 0 < N) (Z : Fin s.L → Mat N) (hZ : ∀ i, IsProjection (Z i)) :
    (∃ row ∈ s.rows, 1 / (A + 1) ^ 2 ≤ normalizedNorm (eval Z row)) ∨
      (∃ i, 1 / (A + 1) ^ 2 ≤ normalizedNorm (pin s x Z i)) := by
  let t : ℝ := 1 / (A + 1) ^ 2
  change (∃ row ∈ s.rows, t ≤ normalizedNorm (eval Z row)) ∨
    (∃ i, t ≤ normalizedNorm (pin s x Z i))
  by_contra hb
  push Not at hb
  let c : ℝ := t ^ 2 * (N : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hr : (s.rows.map fun row => ‖eval Z row‖ ^ 2).sum ≤ (s.rows.length : ℝ) * c := by
    simpa only [List.length_map, nsmul_eq_mul] using
      List.sum_le_length_nsmul (s.rows.map fun row => ‖eval Z row‖ ^ 2) c (by
        intro v hv
        obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hv
        exact norm_sq_le_of_normalized_le hN (eval Z row) (hb.1 row hm).le)
  have hpins : (∑ i, ‖pin s x Z i‖ ^ 2) ≤ (m : ℝ) * c := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => ‖pin s x Z i‖ ^ 2) c
        (fun i _ => norm_sq_le_of_normalized_le hN (pin s x Z i) (hb.2 i).le)
  have hnum : s.rows.length + m ≤ s.size := by
    unfold MatrixSeed.ListOfRows.size
    have := s.slots
    omega
  have hloss : loss s x Z ≤ A * c := calc
    _ ≤ ((s.rows.length : ℝ) + m) * c := by
      rw [loss, add_mul]
      exact add_le_add hr hpins
    _ ≤ (s.size : ℝ) * c := by gcongr; exact_mod_cast hnum
    _ ≤ A * c := mul_le_mul_of_nonneg_right hsize hc
  have hA₀ : 0 ≤ A := by linarith
  have hP₂ : P ^ 2 ≤ A ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg P) hA₀).mpr hP
  have hA₁ : 1 < A + 1 := by linarith only [hA]
  have hpow : A ^ 2 * A < (A + 1) ^ 4 := calc
    _ = A ^ 3 := by ring
    _ ≤ (A + 1) ^ 3 := by gcongr; linarith
    _ < (A + 1) ^ 4 := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (by positivity) hA₁
  have hsmall : A ^ 2 * A * t ^ 2 < 1 := by
    dsimp only [t]
    rw [div_pow, one_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, mul_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa using hpow)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound : P ^ 2 * loss s x Z < (N : ℝ) := calc
    _ ≤ P ^ 2 * (A * c) := mul_le_mul_of_nonneg_left hloss (sq_nonneg _)
    _ ≤ A ^ 2 * (A * c) := mul_le_mul_of_nonneg_right hP₂ (mul_nonneg hA₀ hc)
    _ = (A ^ 2 * A * t ^ 2) * N := by dsimp [c]; ring
    _ < (N : ℝ) := by simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hN'
  exact (not_lt_of_ge (h N hN Z hZ)) hbound

end

end Networks.SeedComplex
