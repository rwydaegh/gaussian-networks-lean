import Networks.MatrixRoundWords
import Networks.MatrixPrintWords
import Networks.Window

/-! Transfer seed soundness between an ambient corner and its own coordinates. -/

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius
open Networks.MatrixClock Networks.MatrixRoundWords

namespace Networks.MatrixForbidden

variable {N : ℕ} {ι κ ρ : Type*} [Fintype κ] [Fintype ρ]

/-- View the printer's signed rows as coefficient-weighted polynomials. -/
def asPolynomial (row : List (Bool × List ι)) : List (ℝ × List ι) :=
  row.map fun t => (if t.1 then -1 else 1, t.2.reverse)

private theorem word_append (A : ι → Mat N) (w : List ι) (i : ι) :
    wordEval 1 A (w ++ [i]) = wordEval 1 A w * A i := by
  induction w with
  | nil => simp [wordEval]
  | cons j w ih => simp [wordEval, ih, Matrix.mul_assoc]

theorem eval_asPolynomial (A : ι → Mat N) (row : List (Bool × List ι)) :
    polynomialEval 1 A (asPolynomial row) = MatrixPrintWords.eval A row := by
  have hw (w : List ι) : wordEval 1 A w.reverse = MatrixPrintWords.word A w := by
    induction w with
    | nil => rfl
    | cons i w ih => simp [List.reverse_cons, word_append, ih, MatrixPrintWords.word]
  induction row with
  | nil => rfl
  | cons t row ih =>
    obtain ⟨b,w⟩ := t
    cases b <;> simp [asPolynomial, polynomialEval, hw, ← ih,
      MatrixPrintWords.eval, MatrixPrintWords.signed]

theorem size_asPolynomial (row : List (Bool × List ι)) :
    polynomialSize (asPolynomial row) = MatrixPrintWords.letters row := by
  induction row with
  | nil => simp [asPolynomial, polynomialSize, MatrixPrintWords.letters]
  | cons t row ih =>
    obtain ⟨b,w⟩ := t
    change |if b then -1 else (1 : ℝ)| * (w.reverse.length : ℝ) +
      polynomialSize (asPolynomial row) =
        ((w.length + MatrixPrintWords.letters row : ℕ) : ℝ)
    rw [ih, Nat.cast_add, List.length_reverse]
    cases b <;> simp

/-- The sum of squared residuals. Every pin takes its scalar from the word. -/
def energy (rows : ρ → List (ℝ × List ι)) (pin : κ → ι) (bit : κ → ℝ)
    (P : Mat N) (A : ι → Mat N) : ℝ :=
  (∑ r, ‖polynomialEval P A (rows r)‖ ^ 2) +
    ∑ k, ‖A (pin k) - bit k • P‖ ^ 2

theorem energy_nonneg (rows : ρ → List (ℝ × List ι)) (pin : κ → ι)
    (bit : κ → ℝ) (P : Mat N) (A : ι → Mat N) : 0 ≤ energy rows pin bit P A := by
  unfold energy
  positivity

private theorem compression_mul {r : ℕ} (W : Matrix (Fin N) (Fin r) ℝ)
    (X Y : Mat N) (hY : W * Wᴴ * Y = Y) :
    (Wᴴ * X * W) * (Wᴴ * Y * W) = Wᴴ * (X * Y) * W := by
  calc
    _ = Wᴴ * (X * (W * Wᴴ * Y)) * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hY]

private theorem compression_norm {r : ℕ} (W : Matrix (Fin N) (Fin r) ℝ)
    (X : Mat N) (hleft : W * Wᴴ * X = X) (hright : X * (W * Wᴴ) = X) :
    ‖Wᴴ * X * W‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = (Wᴴ * (Xᴴ * (W * Wᴴ * X)) * W).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hleft, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hright]

private theorem polynomial_supported (P : Mat N) (A : ι → Mat N)
    (hP : Capacity.Edge.IsProjection P)
    (hleft : ∀ i, P * A i = A i) (hright : ∀ i, A i * P = A i) :
    ∀ p : List (ℝ × List ι), P * polynomialEval P A p = polynomialEval P A p ∧
      polynomialEval P A p * P = polynomialEval P A p := by
  have hw (w : List ι) : P * wordEval P A w = wordEval P A w ∧
      wordEval P A w * P = wordEval P A w := by
    induction w with
    | nil => exact ⟨hP.2, hP.2⟩
    | cons i w ih =>
      constructor
      · change P * (A i * wordEval P A w) = _
        rw [← Matrix.mul_assoc, hleft i]
        rfl
      · change (A i * wordEval P A w) * P = _
        rw [Matrix.mul_assoc, ih.2]
        rfl
  intro p
  induction p with
  | nil => simp [polynomialEval]
  | cons t p ih =>
    obtain ⟨c,w⟩ := t
    constructor
    · simp [polynomialEval, mul_add, (hw w).1, ih.1]
    · simp [polynomialEval, add_mul, (hw w).2, ih.2]

private theorem compress_polynomial {r : ℕ} (W : Matrix (Fin N) (Fin r) ℝ)
    (P : Mat N) (A : ι → Mat N) (hW : Wᴴ * W = 1) (hWP : W * Wᴴ = P)
    (hP : Capacity.Edge.IsProjection P) (hA : ∀ i, P * A i = A i)
    (p : List (ℝ × List ι)) :
    polynomialEval 1 (fun i => Wᴴ * A i * W) p =
      Wᴴ * polynomialEval P A p * W := by
  have hunit : Wᴴ * P * W = 1 := by
    rw [← hWP]
    calc
      _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, one_mul]
  have hw (w : List ι) : P * wordEval P A w = wordEval P A w := by
    cases w with
    | nil => exact hP.2
    | cons i w => change P * (A i * wordEval P A w) = A i * wordEval P A w
                  rw [← Matrix.mul_assoc, hA i]
  have hword (w : List ι) : wordEval 1 (fun i => Wᴴ * A i * W) w =
      Wᴴ * wordEval P A w * W := by
    induction w with
    | nil => exact hunit.symm
    | cons i w ih =>
      simp only [wordEval, ih]
      exact compression_mul W (A i) (wordEval P A w) (by rw [hWP, hw])
  induction p with
  | nil => simp [polynomialEval]
  | cons t p ih =>
    obtain ⟨c,w⟩ := t
    simp only [polynomialEval, hword, ih, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- A seed lower bound stated in every positive finite dimension gives the
same trace bound for the ambient corner, including the zero corner. -/
theorem corner_trace_le (rows : ρ → List (ℝ × List ι)) (pin : κ → ι)
    (bit : κ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (gap : ∀ r : ℕ, 0 < r → ∀ A : ι → Mat r,
      (∀ i, Capacity.Edge.IsProjection (A i)) →
      (r : ℝ) ≤ K * energy rows pin bit 1 A)
    (P : Mat N) (A : ι → Mat N) (hP : Capacity.Edge.IsProjection P)
    (hA : ∀ i, Capacity.Edge.IsProjection (A i))
    (hleft : ∀ i, P * A i = A i) (hright : ∀ i, A i * P = A i) :
    P.trace ≤ K * energy rows pin bit P A := by
  obtain ⟨r,W,hW,hWP⟩ := Window.projection_factor hP
  have htrace : P.trace = (r : ℝ) := by
    rw [← hWP, trace_mul_comm, hW, trace_one, Fintype.card_fin]
  rw [htrace]
  by_cases hr : 0 < r
  · let Ac := fun i => Wᴴ * A i * W
    have hc (i : ι) : Capacity.Edge.IsProjection (Ac i) := by
      constructor
      · have ht : (A i)ᴴ = A i := by simpa using (hA i).1
        have hh : (Ac i)ᴴ = Ac i := by
          simp only [Ac, conjTranspose_mul, conjTranspose_conjTranspose, ht, Matrix.mul_assoc]
        simpa using hh
      · exact (compression_mul W (A i) (A i) (by rw [hWP, hleft])).trans
          (by rw [(hA i).2])
    have hpoly (j : ρ) : ‖polynomialEval 1 Ac (rows j)‖ = ‖polynomialEval P A (rows j)‖ := by
      rw [show polynomialEval 1 Ac (rows j) = Wᴴ * polynomialEval P A (rows j) * W from
        compress_polynomial W P A hW hWP hP hleft (rows j)]
      obtain ⟨hl,hr⟩ := polynomial_supported P A hP hleft hright (rows j)
      exact compression_norm W _ (by rwa [hWP]) (by rwa [hWP])
    have hpin (k : κ) : ‖Ac (pin k) - bit k • 1‖ = ‖A (pin k) - bit k • P‖ := by
      have hunit : Wᴴ * P * W = 1 := by
        rw [← hWP]
        calc
          _ = (Wᴴ * W) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hW, one_mul]
      have he : Ac (pin k) - bit k • 1 = Wᴴ * (A (pin k) - bit k • P) * W := by
        simp only [Ac, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hunit]
      rw [he]
      apply compression_norm W
      · simp only [hWP, mul_sub, mul_smul_comm, hleft, hP.2]
      · simp only [hWP, sub_mul, smul_mul_assoc, hright, hP.2]
    simpa only [energy, hpoly, hpin] using gap r hr Ac hc
  · have hz : r = 0 := by omega
    rw [hz, Nat.cast_zero]
    exact mul_nonneg hK (energy_nonneg rows pin bit P A)

end Networks.MatrixForbidden
