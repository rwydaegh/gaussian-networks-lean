import Networks.MatrixClockLevels
import Mathlib.Analysis.Matrix.Spectrum

/-! Change of basis and the ambient-space spectral level estimates. -/

noncomputable section

namespace Networks.MatrixClock

open Matrix
open scoped Matrix

variable {N : ℕ}

section OperatorNorm

open scoped Matrix.Norms.L2Operator

private theorem conjugate_opNorm (U : unitary (Mat N)) (X : Mat N) :
    opNorm (Unitary.conjStarAlgAut ℝ (Mat N) U X) = opNorm X := by
  change ‖Unitary.conjStarAlgAut ℝ (Mat N) U X‖ = ‖X‖
  rw [Unitary.conjStarAlgAut_apply]
  change ‖(U : Mat N) * X * (star U : unitary (Mat N))‖ = ‖X‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

private theorem opNorm_diagonal_entry (a : Fin N → ℝ) (i : Fin N) :
    |a i| ≤ opNorm (diagonal a) := by
  change |a i| ≤ ‖diagonal a‖
  rw [Matrix.l2_opNorm_diagonal, ← Real.norm_eq_abs]
  exact norm_le_pi_norm a i

private theorem opNorm_eq_zero {X : Mat N} (h : opNorm X = 0) : X = 0 := norm_eq_zero.mp h

private theorem opNorm_smul_real (c : ℝ) (X : Mat N) : opNorm (c • X) = |c| * opNorm X := by
  change ‖c • X‖ = |c| * ‖X‖
  rw [norm_smul, Real.norm_eq_abs]

private theorem unitary_contraction (U : unitary (Mat N)) : Contraction (U : Mat N) := by
  change ‖(U : Mat N)‖ ≤ 1
  rw [← mul_one (U : Mat N), CStarRing.norm_coe_unitary_mul]
  exact contraction_one

end OperatorNorm

open scoped Matrix.Norms.Frobenius

private theorem conjugate_frobenius (U : unitary (Mat N)) (X : Mat N) :
    ‖Unitary.conjStarAlgAut ℝ (Mat N) U X‖ = ‖X‖ := by
  let F := Unitary.conjStarAlgAut ℝ (Mat N) U
  have htrace (Y : Mat N) : (F Y).trace = Y.trace := by
    simp only [F, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
  have hstar : (F X)ᴴ = F Xᴴ := by
    rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose]
  change ‖F X‖ = ‖X‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace, hstar, ← map_mul, htrace]

private theorem conjugate_isProjection (U : unitary (Mat N)) {X : Mat N}
    (hX : Capacity.Edge.IsProjection X) :
    Capacity.Edge.IsProjection (Unitary.conjStarAlgAut ℝ (Mat N) U X) := by
  let F := Unitary.conjStarAlgAut ℝ (Mat N) U
  constructor
  · change (F X)ᵀ = F X
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hX.1]
  · change F X * F X = F X
    rw [← map_mul, hX.2]

private theorem projection_right_support {Q V : Mat N}
    (hQ : Capacity.Edge.IsProjection Q) (hV : Vᵀ * V = 1 - Q) :
    V * (1 - Q) = V := by
  have hsq : ‖V * Q‖ ^ 2 = 0 := by
    rw [Gram.frobenius_sq_eq_trace, conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hQ.1, mul_assoc, ← mul_assoc Vᵀ V Q, hV]
    rw [sub_mul, one_mul, hQ.2, sub_self, mul_zero, trace_zero]
  have hzero : V * Q = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (V * Q)])
  rw [mul_sub, mul_one, hzero, sub_zero]

/-- In a clock eigenbasis, the prescribed projection is exactly the root
indicator. The remainder of the spectrum is bounded above by one half. -/
private theorem diagonal_root {a : Fin N → ℝ} {Q : Mat N}
    (hQ : Capacity.Edge.IsProjection Q) (hAQ : diagonal a * Q = Q)
    (hsep : opNorm (diagonal a - Q) ≤ 1 / 2) :
    Q = spectralIndicator a 1 ∧ ∀ i, a i = 1 ∨ a i ≤ 1 / 2 := by
  let E := spectralIndicator a 1
  have hrow (i j : Fin N) (hi : a i ≠ 1) : Q i j = 0 := by
    have he := congrArg (fun M : Mat N => M i j) hAQ
    simp only [diagonal_mul] at he
    have hfactor : (a i - 1) * Q i j = 0 := by linarith
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hi)
  have hEQ : E * Q = Q := by
    ext i j
    change ((diagonal (fun i => if a i = 1 then 1 else 0) : Mat N) * Q) i j = Q i j
    rw [diagonal_mul]
    by_cases hi : a i = 1
    · simp [hi]
    · simp [hi, hrow i j hi]
  have hED : E * diagonal a = E := by
    dsimp [E, spectralIndicator]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : a i = 1 <;> simp [hi]
  have hQD : Q * diagonal a = Q := by
    have ht := congrArg Matrix.transpose hAQ
    simpa only [Matrix.transpose_mul, hQ.1, Matrix.diagonal_transpose] using ht
  have hY : (E - Q) * (diagonal a - Q) = E - Q := by
    rw [sub_mul, mul_sub, mul_sub, hED, hEQ, hQD, hQ.2]
    abel
  have hnorm := opNorm_mul (E - Q) (diagonal a - Q)
  rw [hY] at hnorm
  have hcontrol := mul_le_mul_of_nonneg_left hsep (opNorm_nonneg (E - Q))
  have hzero : E - Q = 0 := opNorm_eq_zero (by linarith [opNorm_nonneg (E - Q)])
  have hQeq : Q = E := (sub_eq_zero.mp hzero).symm
  refine ⟨hQeq, fun i => ?_⟩
  by_cases hi : a i = 1
  · exact Or.inl hi
  · right
    rw [hQeq] at hsep
    change opNorm (diagonal a - diagonal (fun i => if a i = 1 then 1 else 0)) ≤ 1 / 2 at hsep
    rw [diagonal_sub] at hsep
    have h := (opNorm_diagonal_entry (fun i => a i - if a i = 1 then 1 else 0) i).trans hsep
    simp only [hi, ite_false, sub_zero] at h
    exact (le_abs_self _).trans h

private theorem map_transpose (F : Mat N ≃⋆ₐ[ℝ] Mat N) (X : Mat N) : (F X)ᵀ = F Xᵀ := by
  simp only [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, map_star]

/-- The rounded clock in ambient coordinates, together with the quantitative
bounds used to insert levels between local letters and shift maps. -/
structure SpectralLevels (A Q V : Mat N) where
  B : Mat N
  E : ℕ → Mat N
  projection : ∀ l, Capacity.Edge.IsProjection (E l)
  root : E 0 = Q
  orthogonal : ∀ l k, l ≠ k → E l * E k = 0
  eigen : ∀ l, B * E l = dyadic l • E l
  round_error : ‖A - B‖ ≤ ‖A * V - (2 : ℝ) • (V * A)‖
  letter : ∀ X : Mat N, Contraction X → ∀ l,
    ‖E l * X - X * E l‖ ≤
      (2 : ℝ) ^ (l + 1) * (‖A * X - X * A‖ + 2 * ‖A - B‖)
  shift : ∀ X : Mat N, Contraction X → ∀ l,
    ‖E l * X - X * E (l + 1)‖ ≤
      (2 : ℝ) ^ (l + 1) * (‖A * X - (2 : ℝ) • (X * A)‖ + 3 * ‖A - B‖)

/-- Spectrally round a symmetric clock whose one eigenspace is prescribed and
whose other eigenvalues are at most one half in magnitude. One exact
partial-isometry branch suffices for the rounding bound. -/
theorem exists_spectral_levels (A Q V : Mat N)
    (hA : A.IsHermitian) (hQ : Capacity.Edge.IsProjection Q)
    (hAQ : A * Q = Q) (hsep : opNorm (A - Q) ≤ 1 / 2)
    (hV : Contraction V) (hVgram : Vᵀ * V = 1 - Q) :
    Nonempty (SpectralLevels A Q V) := by
  let a := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Mat N) U
  let W := F.symm V
  have hAeq : A = F (diagonal a) := hA.spectral_theorem
  have hForm : F.symm A = diagonal a := by rw [hAeq, F.symm_apply_apply]
  have hfrob (X : Mat N) : ‖F X‖ = ‖X‖ := conjugate_frobenius U X
  have hop (X : Mat N) : opNorm (F.symm X) = opNorm X := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_symm, conjugate_opNorm]
  have hQt : Capacity.Edge.IsProjection (F.symm Q) := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_symm]
    exact conjugate_isProjection _ hQ
  have htAQ : diagonal a * F.symm Q = F.symm Q := by
    rw [← hForm, ← map_mul, hAQ]
  have htsep : opNorm (diagonal a - F.symm Q) ≤ 1 / 2 := by
    rw [← hForm, ← map_sub, hop]
    exact hsep
  obtain ⟨hQeq, ha⟩ := diagonal_root hQt htAQ htsep
  have hW : Contraction W := by
    change opNorm (F.symm V) ≤ 1
    rwa [hop]
  have hWgram : Wᵀ * W = 1 - spectralIndicator a 1 := by
    dsimp only [W]
    rw [map_transpose, ← map_mul, hVgram, map_sub, map_one, hQeq]
  have hWsupp := projection_right_support (spectralIndicator_projection a 1) hWgram
  obtain ⟨b, hb, hroot, hround⟩ := exists_dyadic_rounding a W ha hW hWgram hWsupp
  let B := F (diagonal b)
  let E := fun l => F (spectralIndicator b (dyadic l))
  have hbroot : spectralIndicator b 1 = spectralIndicator a 1 := by
    unfold spectralIndicator
    congr 1
    funext i
    by_cases hi : a i = 1
    · simp [hi, (hroot i).1 hi]
    · have hbi : b i ≠ 1 := fun h => hi ((hroot i).2 h)
      simp [hi, hbi]
  refine ⟨⟨B, E, fun l => conjugate_isProjection U (spectralIndicator_projection b (dyadic l)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change F (spectralIndicator b (dyadic 0)) = Q
    rw [dyadic_zero, hbroot, ← hQeq, F.apply_symm_apply]
  · intro l k hlk
    change F (spectralIndicator b (dyadic l)) * F (spectralIndicator b (dyadic k)) = 0
    rw [← map_mul]
    have he : spectralIndicator b (dyadic l) * spectralIndicator b (dyadic k) = 0 := by
      unfold spectralIndicator
      rw [diagonal_mul_diagonal, ← Matrix.diagonal_zero]
      congr 1
      funext i
      by_cases hi : b i = dyadic l
      · have hk : b i ≠ dyadic k := by
          intro h
          have inj : Function.Injective dyadic :=
            (pow_right_strictAnti₀ (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)).injective
          exact hlk (inj (hi.symm.trans h))
        simp only [ite_eq_left hi, ite_eq_right hk, mul_zero]
      · simp only [ite_eq_right hi, zero_mul]
    rw [he, map_zero]
  · intro l
    change F (diagonal b) * F (spectralIndicator b (dyadic l)) =
      dyadic l • F (spectralIndicator b (dyadic l))
    rw [← map_mul, ← map_smul]
    congr 1
    unfold spectralIndicator
    rw [diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    by_cases h : b i = dyadic l <;> simp [h]
  · have hD : diagonal (fun i => 2 * a i) = (2 : ℝ) • diagonal a := by
      rw [← diagonal_smul]
      rfl
    have hR : F (diagonal a * W - W * diagonal (fun i => 2 * a i)) =
        A * V - (2 : ℝ) • (V * A) := by
      rw [hD, mul_smul_comm]
      simp only [map_sub, map_mul, map_smul, ← hAeq, W, F.apply_symm_apply]
    change ‖A - F (diagonal b)‖ ≤ _
    rw [← hR, hfrob, hAeq, ← map_sub, hfrob]
    exact hround
  · intro X hX l
    let X₀ := F.symm X
    have hL : F (spectralIndicator b (dyadic l) * X₀ - X₀ * spectralIndicator b (dyadic l)) =
        E l * X - X * E l := by
      simp only [map_sub, map_mul, X₀, E, F.apply_symm_apply]
    have hR : F (diagonal b * X₀ - X₀ * diagonal b) = B * X - X * B := by
      simp only [map_sub, map_mul, X₀, B, F.apply_symm_apply]
    rw [← hL, hfrob]
    refine (dyadic_commutator b hb X₀ l).trans ?_
    rw [← hfrob (diagonal b * X₀ - X₀ * diagonal b), hR]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_smul, abs_one, show (1 : ℝ) + 1 = 2 by norm_num, norm_sub_rev B A] using
        (intertwine_perturbation (A := A) (B := B) hX 1)) (by positivity)
  · intro X hX l
    let X₀ := F.symm X
    have hL : F (spectralIndicator b (dyadic l) * X₀ - X₀ * spectralIndicator b (dyadic (l + 1))) =
        E l * X - X * E (l + 1) := by
      simp only [map_sub, map_mul, X₀, E, F.apply_symm_apply]
    have hR : F (diagonal b * X₀ - (2 : ℝ) • (X₀ * diagonal b)) = B * X - (2 : ℝ) • (X * B) := by
      simp only [map_sub, map_mul, map_smul, X₀, B, F.apply_symm_apply]
    rw [← hL, hfrob]
    refine (dyadic_shift b hb X₀ l).trans ?_
    rw [← hfrob (diagonal b * X₀ - (2 : ℝ) • (X₀ * diagonal b)), hR]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_sub_rev B A, show (1 : ℝ) + 2 = 3 by norm_num] using
        (intertwine_perturbation (A := A) (B := B) hX 2)) (by positivity)

/-- The clock matrix built from a root projection and a local Hermitian contraction. -/
def clockMatrix (Q A₀ : Mat N) : Mat N := Q + (1 / 2 : ℝ) • ((1 - Q) * A₀ * (1 - Q))

/-- One branch of the clock is a unitary restricted to the complement of the root. -/
def clockBranch (Q : Mat N) (W : unitary (Mat N)) : Mat N := (W : Mat N) * (1 - Q)

/-- The precise clock construction gives the ambient spectral levels from its
first branch alone. Any other branch uses the same levels via `SpectralLevels.shift`. -/
theorem exists_clock_spectral_levels (Q A₀ : Mat N) (W : unitary (Mat N))
    (hQ : Capacity.Edge.IsProjection Q) (hA₀ : A₀.IsHermitian) (hC : Contraction A₀) :
    Nonempty (SpectralLevels (clockMatrix Q A₀) Q (clockBranch Q W)) := by
  let S := (1 : Mat N) - Q
  have hSt : Sᵀ = S := by simp [S, hQ.1]
  have hA₀t : A₀ᵀ = A₀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA₀.eq
  have hA : (clockMatrix Q A₀).IsHermitian := by
    change (clockMatrix Q A₀)ᴴ = clockMatrix Q A₀
    rw [conjTranspose_eq_transpose_of_trivial]
    change (Q + (1 / 2 : ℝ) • (S * A₀ * S))ᵀ = _
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      hQ.1, hSt, hA₀t, ← mul_assoc]
    rfl
  have hSQ : S * Q = 0 := by
    simp only [S, sub_mul, one_mul, hQ.2, sub_self]
  have hSS : S * S = S := by
    change S * (1 - Q) = S
    rw [mul_sub, mul_one, hSQ, sub_zero]
  have hAQ : clockMatrix Q A₀ * Q = Q := by
    change (Q + (1 / 2 : ℝ) • (S * A₀ * S)) * Q = Q
    rw [add_mul, smul_mul_assoc, mul_assoc (S * A₀) S Q, hSQ, mul_zero, smul_zero, add_zero, hQ.2]
  have hsep : opNorm (clockMatrix Q A₀ - Q) ≤ 1 / 2 := by
    rw [show clockMatrix Q A₀ - Q = (1 / 2 : ℝ) • (S * A₀ * S) by
      change Q + (1 / 2 : ℝ) • (S * A₀ * S) - Q = _
      abel, opNorm_smul_real, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hS : Contraction S := contraction_complement hQ
    have ht : opNorm (S * A₀ * S) ≤ 1 := (hS.mul hC).mul hS
    linarith
  have hW : (W : Mat N)ᵀ * (W : Mat N) = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self W
  have hVgram : (clockBranch Q W)ᵀ * clockBranch Q W = 1 - Q := by
    change ((W : Mat N) * S)ᵀ * ((W : Mat N) * S) = S
    rw [Matrix.transpose_mul, hSt, mul_assoc, ← mul_assoc (W : Mat N)ᵀ _, hW, one_mul, hSS]
  exact exists_spectral_levels _ Q _ hA hQ hAQ hsep
    ((unitary_contraction W).mul (contraction_complement hQ)) hVgram

/-- A local letter loses at most its level commutator across either side of the corner. -/
theorem projection_letter_leakage {P : Mat N} (hP : Capacity.Edge.IsProjection P) (X : Mat N) :
    ‖(1 - P) * X * P‖ ≤ ‖P * X - X * P‖ ∧ ‖P * X * (1 - P)‖ ≤ ‖P * X - X * P‖ := by
  have hPX : (1 - P) * X * P = (X * P - P * X) * P := by
    simp only [sub_mul, one_mul, mul_assoc X P P, hP.2]
  have hXP : P * X * (1 - P) = (P * X - X * P) * (1 - P) := by
    simp only [sub_mul, mul_sub, mul_one, mul_assoc X P P, hP.2]
    abel
  constructor
  · rw [hPX, norm_sub_rev (P * X) (X * P)]
    exact mul_right_le (contraction_projection hP) _
  · rw [hXP]
    exact mul_right_le (contraction_complement hP) _

#print axioms exists_spectral_levels
#print axioms exists_clock_spectral_levels
#print axioms projection_letter_leakage

end Networks.MatrixClock
