import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! Positive semidefinite families can be normalized to a measurement,
including when their sum is singular. -/

open Matrix BigOperators
open scoped Matrix

namespace Capacity.Measurement

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

private theorem column_eq_zero_of_diag_eq_zero {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {j : n} (hj : M j j = 0) (i : n) :
    M i j = 0 := by
  have h : star (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 := by
    simpa [dotProduct, Matrix.mulVec_single_one, Pi.single_apply, Finset.sum_ite_eq', eq_comm]
  have hi := congrFun (hM.dotProduct_mulVec_zero_iff.mp h) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] using hi

private theorem normalize_diagonal
    (D : ι → Matrix n n ℝ) (hD : ∀ a, (D a).PosSemidef) (a₀ : ι)
    (s : n → ℝ) (hs : 0 ≤ s) (hS : (∑ a, D a) = diagonal s) :
    ∃ R : Matrix n n ℝ, R.PosSemidef ∧ R * R = diagonal s ∧
      ∃ E : ι → Matrix n n ℝ, (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1 ∧
        ∀ a, D a = R * E a * R := by
  classical
  let R := diagonal fun i => Real.sqrt (s i)
  let B := diagonal fun i => (Real.sqrt (s i))⁻¹
  let P := diagonal fun i => if s i = 0 then (0 : ℝ) else 1
  let K := diagonal fun i => if s i = 0 then (1 : ℝ) else 0
  let E := fun a => B * D a * B + if a = a₀ then K else 0
  have hsq (i : n) : Real.sqrt (s i) * Real.sqrt (s i) = s i := by
    rw [← sq, Real.sq_sqrt (hs i)]
  have hsqrt (i : n) (hi : s i ≠ 0) : Real.sqrt (s i) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (hs i) (Ne.symm hi))).ne'
  have hB : Bᴴ = B := by simp [B]
  have hK : K.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by split <;> norm_num
  have hRB : R * B = P := by
    simp only [R, B, P, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : s i = 0
    · simp [hi]
    · simp [hi, hsqrt i hi]
  have hBR : B * R = P := by
    rw [← hRB]
    simp only [R, B, diagonal_mul_diagonal]
    simp_rw [mul_comm]
  have hBSB : B * diagonal s * B = P := by
    simp only [B, P, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : s i = 0
    · simp [hi]
    · simp only [ite_eq_right hi]
      calc
        (Real.sqrt (s i))⁻¹ * s i * (Real.sqrt (s i))⁻¹ =
            (Real.sqrt (s i))⁻¹ * (Real.sqrt (s i) * Real.sqrt (s i)) * (Real.sqrt (s i))⁻¹ :=
          congrArg (fun x => (Real.sqrt (s i))⁻¹ * x * (Real.sqrt (s i))⁻¹) (hsq i).symm
        _ = ((Real.sqrt (s i))⁻¹ * Real.sqrt (s i)) *
              (Real.sqrt (s i) * (Real.sqrt (s i))⁻¹) := by simp only [mul_assoc]
        _ = 1 := by simp [hsqrt i hi]
  have hRKR : R * K * R = 0 := by
    simp only [R, K, diagonal_mul_diagonal]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext i
    by_cases hi : s i = 0 <;> simp [hi]
  have hPK : P + K = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : s i = 0 <;> simp [P, K, hi]
    · simp [P, K, hij]
  have hDcol (a : ι) (i j : n) (hj : s j = 0) : D a i j = 0 := by
    have hsum : ∑ b, D b j j = 0 := by
      simpa [hj] using congrArg (fun M : Matrix n n ℝ => M j j) hS
    have hdiag : D a j j = 0 := by
      apply le_antisymm _ (hD a).diag_nonneg
      calc
        D a j j ≤ ∑ b, D b j j :=
          Finset.single_le_sum (fun b _ => (hD b).diag_nonneg) (Finset.mem_univ a)
        _ = 0 := hsum
    exact column_eq_zero_of_diag_eq_zero (hD a) hdiag i
  have hDrow (a : ι) (i j : n) (hi : s i = 0) : D a i j = 0 := by
    have hsymm := congrArg (fun M : Matrix n n ℝ => M i j) (hD a).isHermitian.eq
    simpa [hDcol a j i hi] using hsymm.symm
  have hPDP (a : ι) : P * D a * P = D a := by
    ext i j
    simp only [P, mul_diagonal, diagonal_mul]
    by_cases hi : s i = 0
    · simp [hi, hDrow a i j hi]
    · by_cases hj : s j = 0
      · simp [hj, hDcol a i j hj]
      · simp [hi, hj]
  refine ⟨R, Matrix.PosSemidef.diagonal (fun i => Real.sqrt_nonneg (s i)), ?_,
    E, ?_, ?_, ?_⟩
  · simp only [R, diagonal_mul_diagonal]
    congr 1
    exact funext hsq
  · intro a
    apply Matrix.PosSemidef.add
    · simpa only [hB] using (hD a).conjTranspose_mul_mul_same B
    · split <;> first | exact hK | exact Matrix.PosSemidef.zero
  · rw [show (∑ a, E a) = B * (∑ a, D a) * B + K by
          simp [E, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul],
        hS, hBSB, hPK]
  · intro a
    have hmain : R * (B * D a * B) * R = D a := by
      calc
        R * (B * D a * B) * R = (R * B) * D a * (B * R) := by simp [mul_assoc]
        _ = D a := by rw [hRB, hBR, hPDP]
    simp only [E, mul_add, add_mul, hmain]
    split <;> simp [hRKR]

/-- Normalize a positive semidefinite family. The construction puts the
projection onto the kernel of the sum in a single answer. -/
theorem exists_povm_normalization [Nonempty ι]
    (D : ι → Matrix n n ℝ) (hD : ∀ a, (D a).PosSemidef) :
    ∃ R : Matrix n n ℝ, R.PosSemidef ∧ R * R = (∑ a, D a) ∧
      ∃ E : ι → Matrix n n ℝ, (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1 ∧
        ∀ a, D a = R * E a * R := by
  classical
  let S := ∑ a, D a
  have hS : S.PosSemidef := Matrix.posSemidef_sum _ fun a _ => hD a
  let U := hS.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  let D' := fun a => F.symm (D a)
  have hmap (M : Matrix n n ℝ) (hM : M.PosSemidef) : (F M).PosSemidef := by
    simpa [F, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hM.mul_mul_conjTranspose_same (U : Matrix n n ℝ)
  have hD' (a : ι) : (D' a).PosSemidef := by
    simpa [D', F, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      (hD a).conjTranspose_mul_mul_same (U : Matrix n n ℝ)
  have hS' : (∑ a, D' a) = diagonal hS.isHermitian.eigenvalues := by
    change (∑ a, F.symm (D a)) = _
    rw [← map_sum]
    exact hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨R, hR, hRR, E, hE, hsum, hDE⟩ :=
    normalize_diagonal D' hD' (Classical.choice ‹Nonempty ι›)
      hS.isHermitian.eigenvalues hS.eigenvalues_nonneg hS'
  refine ⟨F R, hmap R hR, ?_, (fun a => F (E a)), (fun a => hmap _ (hE a)), ?_, ?_⟩
  · rw [← map_mul, hRR, ← hS']
    simp [D', ← map_sum]
  · rw [← map_sum, hsum, map_one]
  · intro a
    rw [← map_mul, ← map_mul, ← hDE]
    simp [D']

/-- The squared Frobenius distance from the identity of a positive square
root is at most that of its square. Dividing by the dimension gives the
same inequality for the squared normalized Frobenius norms. -/
theorem square_root_error_sq_le (R : Matrix n n ℝ) (hR : R.PosSemidef) :
    ((R - 1)ᴴ * (R - 1)).trace ≤ ((R * R - 1)ᴴ * (R * R - 1)).trace := by
  have hRH : Rᴴ = R := hR.isHermitian.eq
  have hcore : (R * R + (R + R)).PosSemidef := by
    have hsq : (R * R).PosSemidef :=
      by simpa only [hRH] using Matrix.posSemidef_conjTranspose_mul_self R
    exact hsq.add (hR.add hR)
  have hdiff :
      (R * R - 1)ᴴ * (R * R - 1) - (R - 1)ᴴ * (R - 1) =
        (R - 1)ᴴ * (R * R + (R + R)) * (R - 1) := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hRH]
    noncomm_ring
  have h := (hcore.conjTranspose_mul_mul_same (R - 1)).trace_nonneg
  rw [← hdiff, trace_sub] at h
  exact sub_nonneg.mp h

omit [Fintype n] in
/-- Each member of a positive semidefinite family summing to the identity
is bounded above by the identity. -/
theorem povm_complement_posSemidef (E : ι → Matrix n n ℝ)
    (hE : ∀ a, (E a).PosSemidef) (hsum : (∑ a, E a) = 1) (a : ι) :
    (1 - E a).PosSemidef := by
  classical
  have h := Finset.sum_erase_add (s := Finset.univ) E (Finset.mem_univ a)
  rw [hsum, ← eq_sub_iff_add_eq] at h
  rw [← h]
  exact Matrix.posSemidef_sum _ fun b _ => hE b

private theorem complement_sq_posSemidef (E : Matrix n n ℝ)
    (hE : E.PosSemidef) (hcomp : (1 - E).PosSemidef) : (1 - E * E).PosSemidef := by
  obtain ⟨T, hT, hTT, _⟩ :=
    exists_povm_normalization (fun _ : Unit => E) (fun _ => hE)
  have heq : T * T = E := by simpa using hTT
  have hTH : Tᴴ = T := hT.isHermitian.eq
  have hEH : Eᴴ = E := hE.isHermitian.eq
  have hform : 1 - E * E = (1 - E)ᴴ * (1 - E) +
      (Tᴴ * (1 - E) * T + Tᴴ * (1 - E) * T) := by
    simp only [conjTranspose_sub, conjTranspose_one, hEH, hTH]
    rw [← heq]
    noncomm_ring
  rw [hform]
  have hterm := hcomp.conjTranspose_mul_mul_same T
  exact (Matrix.posSemidef_conjTranspose_mul_self (1 - E)).add (hterm.add hterm)

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_sq (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = (Mᴴ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

private theorem frobenius_norm_mul_right_le (H B : Matrix n n ℝ)
    (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hbound : (c • 1 - B * B).PosSemidef) :
    ‖H * B‖ ≤ Real.sqrt c * ‖H‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hc, frobenius_norm_sq, frobenius_norm_sq, conjTranspose_mul, hB.eq]
  have htrace : (B * Hᴴ * (H * B)).trace = (H * (B * B) * Hᴴ).trace := by
    calc
      (B * Hᴴ * (H * B)).trace = ((B * Hᴴ * H) * B).trace := by simp only [mul_assoc]
      _ = (B * (B * Hᴴ * H)).trace := trace_mul_comm _ _
      _ = (((B * B) * Hᴴ) * H).trace := by simp only [mul_assoc]
      _ = (H * (B * B) * Hᴴ).trace := by
        rw [trace_mul_comm]
        simp only [mul_assoc]
  rw [htrace]
  have h := (hbound.mul_mul_conjTranspose_same H).trace_nonneg
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, trace_sub,
    trace_smul, smul_eq_mul, trace_mul_comm H Hᴴ] at h
  exact sub_nonneg.mp h

/-- Frobenius version of the measurement perturbation bound. For normalized
trace pairings against a positive contraction, this gives the same constant
as the trace-norm bound, by Cauchy--Schwarz. -/
theorem measurement_error_frobenius (R E : Matrix n n ℝ) (hR : R.PosSemidef)
    (hE : E.PosSemidef) (hcomp : (1 - E).PosSemidef)
    (A : ℝ) (hA : 0 ≤ A) (hbound : (A • 1 - R * R).PosSemidef) :
    ‖R * E * R - E‖ ≤ (1 + Real.sqrt A) * ‖R * R - 1‖ := by
  have hEbound : ((1 : ℝ) • 1 - E * E).PosSemidef := by
    simpa using complement_sq_posSemidef E hE hcomp
  have hRE : ‖(R - 1) * E‖ ≤ ‖R - 1‖ := by
    simpa using frobenius_norm_mul_right_le (R - 1) E hE.isHermitian zero_le_one hEbound
  have hER : ‖E * (R - 1)‖ ≤ ‖R - 1‖ := by
    rw [← frobenius_norm_conjTranspose (E * (R - 1))]
    simpa only [conjTranspose_mul, hE.isHermitian.eq, conjTranspose_sub,
      hR.isHermitian.eq, conjTranspose_one] using hRE
  have hsplit : R * E * R - E = ((R - 1) * E) * R + E * (R - 1) := by
    noncomm_ring
  have hroot : ‖R - 1‖ ≤ ‖R * R - 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [frobenius_norm_sq] using square_root_error_sq_le R hR
  calc
    ‖R * E * R - E‖ ≤ ‖((R - 1) * E) * R‖ + ‖E * (R - 1)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ Real.sqrt A * ‖(R - 1) * E‖ + ‖R - 1‖ :=
      add_le_add (frobenius_norm_mul_right_le _ R hR.isHermitian hA hbound) hER
    _ ≤ Real.sqrt A * ‖R - 1‖ + ‖R - 1‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hRE (Real.sqrt_nonneg A)) le_rfl
    _ = (1 + Real.sqrt A) * ‖R - 1‖ := by rw [add_mul, one_mul, add_comm]
    _ ≤ (1 + Real.sqrt A) * ‖R * R - 1‖ :=
      mul_le_mul_of_nonneg_left hroot (add_nonneg zero_le_one (Real.sqrt_nonneg A))

/-- Cauchy--Schwarz for the trace pairing in the Frobenius norm. -/
theorem abs_trace_mul_le_frobenius (H C : Matrix n n ℝ) :
    |(H * C).trace| ≤ ‖H‖ * ‖C‖ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun p => H p.1 p.2) (fun p => C p.2 p.1)
  have hHC : (H * C).trace = ∑ p : n × n, H p.1 p.2 * C p.2 p.1 := by
    simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  have hH : ‖H‖ ^ 2 = ∑ p : n × n, (H p.1 p.2) ^ 2 := by
    rw [frobenius_norm_sq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Fintype.sum_prod_type, pow_two]
    exact Finset.sum_comm
  have hC : ‖C‖ ^ 2 = ∑ p : n × n, (C p.2 p.1) ^ 2 := by
    rw [frobenius_norm_sq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Fintype.sum_prod_type, pow_two]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rwa [sq_abs, hHC, mul_pow, hH, hC]

/-- Replacing one measurement factor in a losing-pair trace changes the
trace by at most the Frobenius error times the square root of the dimension. -/
theorem measurement_error_trace (R E C : Matrix n n ℝ) (hR : R.PosSemidef)
    (hE : E.PosSemidef) (hEcomp : (1 - E).PosSemidef)
    (hC : C.PosSemidef) (hCcomp : (1 - C).PosSemidef)
    (A : ℝ) (hA : 0 ≤ A) (hbound : (A • 1 - R * R).PosSemidef) :
    |((R * E * R - E) * C).trace| ≤
      (1 + Real.sqrt A) * ‖R * R - 1‖ * Real.sqrt (Fintype.card n) := by
  have hCbound : ((1 : ℝ) • 1 - C * C).PosSemidef := by
    simpa using complement_sq_posSemidef C hC hCcomp
  have hCnorm : ‖C‖ ≤ ‖(1 : Matrix n n ℝ)‖ := by
    simpa using frobenius_norm_mul_right_le (1 : Matrix n n ℝ) C hC.isHermitian
      zero_le_one hCbound
  have hnorm1 : ‖(1 : Matrix n n ℝ)‖ = Real.sqrt (Fintype.card n) := by
    rw [← Real.sqrt_sq (norm_nonneg ((1 : Matrix n n ℝ))),
      frobenius_norm_sq, conjTranspose_one, one_mul, trace_one]
  rw [hnorm1] at hCnorm
  exact (abs_trace_mul_le_frobenius _ _).trans
    (mul_le_mul (measurement_error_frobenius R E hR hE hEcomp A hA hbound)
      hCnorm (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))

/-- A family of positive contractions admits a measurement with a
Frobenius error bound uniform in the matrix dimension. -/
theorem exists_povm_normalization_frobenius [Nonempty ι]
    (D : ι → Matrix n n ℝ) (hD : ∀ a, (D a).PosSemidef)
    (hcomp : ∀ a, (1 - D a).PosSemidef) :
    ∃ E : ι → Matrix n n ℝ, (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1 ∧
      ∀ a, ‖D a - E a‖ ≤ (1 + Real.sqrt (Fintype.card ι)) * ‖(∑ b, D b) - 1‖ := by
  obtain ⟨R, hR, hRR, E, hE, hsum, hDE⟩ := exists_povm_normalization D hD
  have hbound : ((Fintype.card ι : ℝ) • 1 - R * R).PosSemidef := by
    rw [hRR]
    have h := Matrix.posSemidef_sum Finset.univ fun a _ => hcomp a
    simpa [Finset.sum_sub_distrib, Nat.cast_smul_eq_nsmul] using h
  refine ⟨E, hE, hsum, ?_⟩
  intro a
  simpa only [← hRR, hDE a] using
    measurement_error_frobenius R (E a) hR (hE a) (povm_complement_posSemidef E hE hsum a)
      (Fintype.card ι) (Nat.cast_nonneg _) hbound

/-- The trace norm per coordinate of a Hermitian real matrix. Its singular
values are the absolute values of its eigenvalues. -/
noncomputable def normalizedHermitianTraceNorm {H : Matrix n n ℝ}
    (hH : H.IsHermitian) : ℝ :=
  (∑ i, |hH.eigenvalues i|) / Fintype.card n

private theorem abs_eigenvalues_sum_le (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    (∑ i, |hH.eigenvalues i|) ≤ ‖H‖ * Real.sqrt (Fintype.card n) := by
  let U := hH.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  have hsp : H = F (diagonal hH.eigenvalues) := hH.spectral_theorem
  have hsq : ‖H‖ ^ 2 = ∑ i, (hH.eigenvalues i) ^ 2 := by
    rw [frobenius_norm_sq, hH.eq]
    calc
      (H * H).trace = (F (diagonal fun i => hH.eigenvalues i * hH.eigenvalues i)).trace := by
        rw [← diagonal_mul_diagonal, map_mul, ← hsp]
      _ = ∑ i, (hH.eigenvalues i) ^ 2 := by
        simp only [F, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
          Unitary.coe_star_mul_self, one_mul, trace_diagonal, pow_two]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, hsq, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |hH.eigenvalues i|) (fun _ => (1 : ℝ))

/-- The paper's trace-norm perturbation bound, with both matrix norms
normalized per coordinate. -/
theorem measurement_error_trace_norm (R E : Matrix n n ℝ) (hR : R.PosSemidef)
    (hE : E.PosSemidef) (hcomp : (1 - E).PosSemidef)
    (A : ℝ) (hA : 0 ≤ A) (hbound : (A • 1 - R * R).PosSemidef)
    (hH : (R * E * R - E).IsHermitian) :
    normalizedHermitianTraceNorm hH ≤
      (1 + Real.sqrt A) * (‖R * R - 1‖ / Real.sqrt (Fintype.card n)) := by
  have h := (abs_eigenvalues_sum_le _ hH).trans
    (mul_le_mul_of_nonneg_right
      (measurement_error_frobenius R E hR hE hcomp A hA hbound) (Real.sqrt_nonneg _))
  calc
    normalizedHermitianTraceNorm hH ≤
        ((1 + Real.sqrt A) * ‖R * R - 1‖ * Real.sqrt (Fintype.card n)) / Fintype.card n :=
      div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_div_assoc, Real.sqrt_div_self, ← div_eq_mul_inv, mul_div_assoc]

end Capacity.Measurement
