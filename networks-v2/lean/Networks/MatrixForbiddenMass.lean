import Networks.MatrixForbiddenRound
import Networks.MatrixSeed

/-! Sum the ambient residual energies over all forbidden word corners. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixClock Networks.MatrixRoundWords Networks.MatrixBlocks

namespace Networks.MatrixForbidden

variable {N m : ℕ}

theorem projection_mul_of_commute {P Q : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (h : P * Q = Q * P) : Capacity.Edge.IsProjection (P * Q) := by
  constructor
  · rw [transpose_mul, hP.1, hQ.1, ← h]
  · calc
      _ = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h, ← Matrix.mul_assoc P P Q, hP.2, Matrix.mul_assoc, hQ.2]

private theorem poly_restrict {ι : Type*} (P : Mat N) (A : ι → Mat N)
    (hP : Capacity.Edge.IsProjection P) (h : ∀ i, P * A i = A i * P)
    (row : List (ℝ × List ι)) :
    polynomialEval P (fun i => A i * P) row = polynomialEval 1 A row * P := by
  have hw (w : List ι) : P * wordEval 1 A w = wordEval 1 A w * P := by
    induction w with
    | nil => simp [wordEval]
    | cons i w ih =>
      rw [wordEval, ← Matrix.mul_assoc, h i, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
  have hw' (w : List ι) : wordEval P (fun i => A i * P) w = wordEval 1 A w * P := by
    induction w with
    | nil => simp [wordEval]
    | cons i w ih =>
      simp only [wordEval, ih]
      calc
        _ = A i * (P * wordEval 1 A w) * P := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hw, Matrix.mul_assoc (A i), Matrix.mul_assoc (wordEval 1 A w), hP.2,
            ← Matrix.mul_assoc]
  induction row with
  | nil => simp [polynomialEval]
  | cons t row ih =>
    obtain ⟨c,w⟩ := t
    simp only [polynomialEval, hw', ih, Matrix.add_mul, Matrix.smul_mul]

def seedRows (s : MatrixSeed.ListOfRows m) (r : Fin s.rows.length) :=
  asPolynomial s.rows[r]

def bitPin (s : MatrixSeed.ListOfRows m) : Fin m → Fin s.L := Fin.castLE s.slots

theorem seed_gap_energy (s : MatrixSeed.ListOfRows m) (x : Fin m → Bool) (C : ℝ)
    (hgap : s.Gap x C) (r : ℕ) (hr : 0 < r) (Z : Fin s.L → Mat r)
    (hZ : ∀ i, Capacity.Edge.IsProjection (Z i)) :
    (r : ℝ) ≤ C ^ 2 * energy (seedRows s) (bitPin s) (fun i => bitScalar (x i)) 1 Z := by
  have h := hgap r hr Z hZ
  convert h using 2
  unfold MatrixSeed.ListOfRows.loss energy seedRows bitPin
  congr 1
  · simp only [eval_asPolynomial, ← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map s.rows
      (fun row => ‖MatrixPrintWords.eval Z row‖ ^ 2))
  · apply Finset.sum_congr rfl
    intro i _
    cases hx : x i <;> simp [hx, bitScalar]

set_option maxHeartbeats 600000 in
/-- Energy on the forbidden claim blocks is bounded by the energy of the
whole claim. There is no factor for the number of forbidden words. -/
theorem claim_trace_le (s : MatrixSeed.ListOfRows m)
    (P : Partition (Fin m → Bool) (Fin N)) (hunit : P.unit = 1)
    (E : Mat N) (hE : Capacity.Edge.IsProjection E)
    (hEP : ∀ u, E * P.proj u = P.proj u * E)
    (X : Fin m → Mat N)
    (hbits : ∀ k u, X k * P.proj u = bitScalar (u k) • P.proj u)
    (A : Fin s.L → Mat N) (hA : ∀ i, Capacity.Edge.IsProjection (A i))
    (hAr : ∀ u i, (E * P.proj u) * A i = A i * (E * P.proj u))
    (hXE : ∀ k, X k * E = E * X k)
    (bad : Finset (Fin m → Bool)) (C : ℝ) (gap : ∀ u ∈ bad, s.Gap u C) :
    (P.select bad * E).trace ≤ C ^ 2 *
      ((∑ r : Fin s.rows.length, ‖polynomialEval 1 A (seedRows s r) * E‖ ^ 2) +
        ∑ k, ‖(A (bitPin s k) - X k) * E‖ ^ 2) := by
  let R (u : Fin m → Bool) := E * P.proj u
  have hR (u : Fin m → Bool) : Capacity.Edge.IsProjection (R u) :=
    projection_mul_of_commute hE (P.isProjection u) (hEP u)
  have hc (u : Fin m → Bool) (hu : u ∈ bad) :
      (R u).trace ≤ C ^ 2 * energy (seedRows s) (bitPin s) (fun k => bitScalar (u k))
        (R u) (fun i => A i * R u) := by
    apply corner_trace_le _ _ _ (sq_nonneg _) (seed_gap_energy s u C (gap u hu)) _ _ (hR u)
    · intro i
      exact projection_mul_of_commute (hA i) (hR u) (hAr u i).symm
    · intro i
      rw [← Matrix.mul_assoc, hAr, Matrix.mul_assoc, (hR u).2]
    · intro i
      rw [Matrix.mul_assoc, (hR u).2]
  have hpin (u : Fin m → Bool) (k : Fin m) :
      A (bitPin s k) * R u - bitScalar (u k) • R u =
        ((A (bitPin s k) - X k) * E) * P.proj u := by
    have hh : X k * R u = bitScalar (u k) • R u := by
      change X k * (E * P.proj u) = _
      rw [← Matrix.mul_assoc, hXE k, Matrix.mul_assoc, hbits, Matrix.mul_smul]
    rw [← hh]
    simp only [R, Matrix.sub_mul, Matrix.mul_assoc]
  have hsum (Q : Mat N) : (∑ u ∈ bad, ‖Q * P.proj u‖ ^ 2) ≤ ‖Q‖ ^ 2 := by
    rw [norm_sq_right P Q (by rw [hunit, Matrix.mul_one])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hrow (u : Fin m → Bool) (r : Fin s.rows.length) :
      polynomialEval (R u) (fun i => A i * R u) (seedRows s r) =
        (polynomialEval 1 A (seedRows s r) * E) * P.proj u := by
    rw [poly_restrict _ _ (hR u) (hAr u)]
    exact (Matrix.mul_assoc _ _ _).symm
  have hrows :
      (∑ u ∈ bad, ∑ r : Fin s.rows.length,
        ‖(polynomialEval 1 A (seedRows s r) * E) * P.proj u‖ ^ 2) ≤
      ∑ r : Fin s.rows.length, ‖polynomialEval 1 A (seedRows s r) * E‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ => hsum (polynomialEval 1 A (seedRows s r) * E)
  have hpins :
      (∑ u ∈ bad, ∑ k, ‖((A (bitPin s k) - X k) * E) * P.proj u‖ ^ 2) ≤
      ∑ k, ‖(A (bitPin s k) - X k) * E‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => hsum ((A (bitPin s k) - X k) * E)
  have htotal :
      (∑ u ∈ bad, energy (seedRows s) (bitPin s) (fun k => bitScalar (u k))
        (R u) (fun i => A i * R u)) ≤
      (∑ r : Fin s.rows.length, ‖polynomialEval 1 A (seedRows s r) * E‖ ^ 2) +
        ∑ k, ‖(A (bitPin s k) - X k) * E‖ ^ 2 := by
    simp only [energy, hrow, hpin, Finset.sum_add_distrib]
    exact add_le_add hrows hpins
  have htrace : (P.select bad * E).trace = ∑ u ∈ bad, (R u).trace := by
    simp only [Partition.select, Matrix.sum_mul, Matrix.trace_sum, R, hEP]
  rw [htrace]
  calc
    _ ≤ ∑ u ∈ bad, C ^ 2 * energy (seedRows s) (bitPin s) (fun k => bitScalar (u k))
        (R u) (fun i => A i * R u) := Finset.sum_le_sum hc
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htotal (sq_nonneg _)

end Networks.MatrixForbidden
