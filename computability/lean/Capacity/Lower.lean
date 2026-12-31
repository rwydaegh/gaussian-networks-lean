import Capacity.Cayley
import Capacity.Tangent

/-! The converse perturbation estimate in blocks.tex. The operator norm
of the first variation controls the error independently of the block size. -/
namespace Capacity.Lower
noncomputable section

open Matrix Tangent
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B D P R Z : Matrix ι ι ℝ} {M s : ℝ}

/-- The error coefficient for bounds on the norms of A, B, R and Z. -/
def error (a b r M : ℝ) : ℝ :=
  b * M ^ 2 + r * (M ^ 2 + M) + 2 * a ^ 2 * M ^ 2 * (M ^ 2 + 2 * M)

private theorem trace_bound (U V : Matrix ι ι ℝ) :
    |(U * V).trace| ≤ ‖U‖ * ‖V‖ * (Fintype.card ι : ℝ) := by
  have h := quadratic_trace (U * V) (1 : Matrix ι ι ℝ)
  simp only [transpose_one, mul_one, one_mul, frobSq, trace_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_mul_le U V) (by positivity))

private theorem frob_diff (X Y : Matrix ι ι ℝ) :
    |frobSq X - frobSq Y| ≤ (‖X‖ + ‖Y‖) * ‖X - Y‖ * (Fintype.card ι : ℝ) := by
  have e : (Yᵀ * X).trace = (Xᵀ * Y).trace := by
    rw [← trace_transpose (Yᵀ * X), transpose_mul, transpose_transpose]
  have h : frobSq X - frobSq Y = ((X + Y)ᵀ * (X - Y)).trace := by
    simp only [frobSq, transpose_add, add_mul, mul_sub, trace_add, trace_sub, e]
    ring
  rw [h]
  refine (trace_bound _ _).trans ?_
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)) (by positivity)

private theorem norm_comm (A X : Matrix ι ι ℝ) :
    ‖comm A X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring)

private theorem distance (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Z‖ ≤ M)
    (he : ‖P - D - s • Z‖ ≤ s ^ 2 * M ^ 2) :
    ‖P - D‖ ≤ s * (M ^ 2 + M) := by
  calc
    _ ≤ ‖P - D - s • Z‖ + ‖s • Z‖ := norm_le_norm_sub_add _ _
    _ ≤ s ^ 2 * M ^ 2 + s * M := by
      rw [norm_smul, Real.norm_of_nonneg hs]
      exact add_le_add he (mul_le_mul_of_nonneg_left hM hs)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (show s ^ 2 ≤ s by nlinarith)
        (sq_nonneg M)) _

private theorem comm_diff (ha : A * D = D * A)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Z‖ ≤ M)
    (he : ‖P - D - s • Z‖ ≤ s ^ 2 * M ^ 2) :
    |frobSq (comm A P) - s ^ 2 * frobSq (comm A Z)| ≤
      4 * ‖A‖ ^ 2 * M ^ 2 * (M ^ 2 + 2 * M) * (Fintype.card ι : ℝ) * s ^ 3 := by
  have hm := (norm_nonneg _).trans hM
  have eq : comm A P - s • comm A Z = comm A (P - D - s • Z) := by
    simp only [Tangent.comm, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ha, smul_sub]
    abel
  have ed : ‖comm A P - s • comm A Z‖ ≤ 2 * ‖A‖ * (s ^ 2 * M ^ 2) := by
    rw [eq]
    exact (norm_comm _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have ep : ‖comm A P‖ ≤ 2 * ‖A‖ * (s * (M ^ 2 + M)) := by
    have e : comm A P = comm A (P - D) := by
      simp only [Tangent.comm, mul_sub, sub_mul, ha]
      abel
    rw [e]
    exact (norm_comm _ _).trans (mul_le_mul_of_nonneg_left (distance hs hs1 hM he) (by positivity))
  have ez : ‖s • comm A Z‖ ≤ s * (2 * ‖A‖ * M) := by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left
      ((norm_comm _ _).trans (mul_le_mul_of_nonneg_left hM (by positivity))) hs
  have hf : frobSq (s • comm A Z) = s ^ 2 * frobSq (comm A Z) := by
    simp only [frobSq, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    ring
  rw [← hf]
  refine (frob_diff _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add ep ez) ed (norm_nonneg _) (by positivity))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))).trans_eq (by ring)

/-- The second-order expansion is two-sided for any projection with the
stated quadratic approximation. -/
theorem expansion (hA : Aᵀ = A) (hP : Pᵀ = P) (hp : P * P = P)
    (ha : A * D = D * A) (hb : (B * D).trace = 0) (R : Matrix ι ι ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Z‖ ≤ M)
    (he : ‖P - D - s • Z‖ ≤ s ^ 2 * M ^ 2) :
    |objective A B R P s -
      s ^ 2 * ((B * Z).trace - frobSq (comm A Z) / 2 + (R * D).trace)| ≤
        error ‖A‖ ‖B‖ ‖R‖ M * (Fintype.card ι : ℝ) * s ^ 3 := by
  have b := (trace_bound B (P - D - s • Z)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity))
  rw [mul_sub, mul_sub, mul_smul_comm, trace_sub, trace_sub, trace_smul, hb, smul_eq_mul] at b
  have r := (trace_bound R (P - D)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (distance hs hs1 hM he) (norm_nonneg _)) (by positivity))
  rw [mul_sub, trace_sub] at r
  obtain ⟨cl, cu⟩ := abs_le.mp (comm_diff ha hs hs1 hM he)
  obtain ⟨bl, bu⟩ := abs_le.mp b
  obtain ⟨rl, ru⟩ := abs_le.mp r
  rw [objective, penalty hA hP hp, error, abs_le]
  constructor
  · linarith only [cu, mul_le_mul_of_nonneg_left bl hs, mul_le_mul_of_nonneg_left rl (sq_nonneg s)]
  · linarith only [cl, mul_le_mul_of_nonneg_left bu hs, mul_le_mul_of_nonneg_left ru (sq_nonneg s)]

/-- A tangent direction is realized at the original rank. -/
theorem objective_lower (hA : Aᵀ = A) (hd : Dᵀ = D) (hi : D * D = D)
    (ha : A * D = D * A) (hb : (B * D).trace = 0)
    (hz : Zᵀ = Z) (ht : tangent D Z = Z) (R : Matrix ι ι ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Z‖ ≤ M) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = D.trace ∧ P.rank = D.rank ∧
      s ^ 2 * ((B * Z).trace - frobSq (comm A Z) / 2 + (R * D).trace) -
        error ‖A‖ ‖B‖ ‖R‖ M * (Fintype.card ι : ℝ) * s ^ 3 ≤ objective A B R P s := by
  obtain ⟨P, _, _, h⟩ := Cayley.realize hd hi hz ht
  obtain ⟨hP, hp, htr, hr, he⟩ := h s
  refine ⟨P s, hP, hp, htr, hr, ?_⟩
  have he' := he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2)
    (sq_nonneg s))
  have hl := (abs_le.mp (expansion hA hP hp ha hb R hs hs1 hM he')).1
  linarith only [hl]

/-- The residual square in the upper bound vanishes when the commutator
of the tangent direction equals the tangent projection of Kᵀ. -/
theorem saturated (hA : Aᵀ = A) (hd : Dᵀ = D) (hi : D * D = D)
    (ha : A * D = D * A) (K : Matrix ι ι ℝ)
    (hz : Zᵀ = Z) (ht : tangent D Z = Z) (hc : comm A Z = tangent D Kᵀ)
    (R : Matrix ι ι ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Z‖ ≤ M) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = D.trace ∧ P.rank = D.rank ∧
      s ^ 2 * (frobSq (tangent D Kᵀ) / 2 + (R * D).trace) -
        error ‖A‖ ‖comm K A‖ ‖R‖ M * (Fintype.card ι : ℝ) * s ^ 3 ≤
          objective A (comm K A) R P s := by
  have hb : (comm K A * D).trace = 0 := by
    rw [Tangent.comm, sub_mul, trace_sub, trace_mul_cycle A K D, ← ha, trace_mul_cycle A D K]
    simp
  have e := complete_square hd hi ha K (Z + D) 1
  dsimp only at e
  rw [add_sub_cancel_right, ht, one_mul, one_smul, hc, sub_self, one_pow, one_mul,
    show frobSq (0 : Matrix ι ι ℝ) = 0 by simp [frobSq], sub_zero] at e
  have h := objective_lower hA hd hi ha hb hz ht R hs hs1 hM
  rw [hc, e] at h
  exact h

/-- Projecting onto the tangent space is contractive also in operator norm. -/
theorem norm_tangent (hd : Dᵀ = D) (hi : D * D = D) (Y : Matrix ι ι ℝ) :
    ‖tangent D Y‖ ≤ ‖Y‖ := by
  let U := 1 - 2 * D
  have hu : Uᵀ * U = 1 := reflection hd hi
  have hn : ‖U‖ ≤ 1 := by
    have e := l2_opNorm_conjTranspose_mul_self U
    have i := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
    rw [conjTranspose_eq_transpose_of_trivial, hu] at e
    rw [conjTranspose_one, one_mul] at i
    have : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by nlinarith
    nlinarith
  have h₁ : ‖U * Y‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have h₂ : ‖U * Y * U‖ ≤ ‖Y‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans h₁)
  have e : (2 : ℝ) • tangent D Y = Y - U * Y * U := by
    rw [two_smul]
    unfold U tangent
    noncomm_ring
  have h := norm_sub_le Y (U * Y * U)
  rw [← e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

/-- Y is the symmetric matrix obtained by dividing the upper blocks of K
by their eigenvalue spacings. Its tangent projection cancels the square. -/
theorem lifted_lower (hA : Aᵀ = A) (hd : Dᵀ = D) (hi : D * D = D)
    (ha : A * D = D * A) (K : Matrix ι ι ℝ)
    {Y : Matrix ι ι ℝ} (hy : Yᵀ = Y) (hc : comm A Y = Kᵀ)
    (R : Matrix ι ι ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hM : ‖Y‖ ≤ M) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧ P * P = P ∧ P.trace = D.trace ∧ P.rank = D.rank ∧
      s ^ 2 * (frobSq (tangent D Kᵀ) / 2 + (R * D).trace) -
        error ‖A‖ ‖comm K A‖ ‖R‖ M * (Fintype.card ι : ℝ) * s ^ 3 ≤
          objective A (comm K A) R P s := by
  have e : comm A (Y + D) = comm A Y := by
    simp only [Tangent.comm, mul_add, add_mul, ha]
    abel
  have hz := Tangent.commute ha (Y + D)
  rw [add_sub_cancel_right, e, hc] at hz
  exact saturated hA hd hi ha K (Tangent.symm hd hy) (idempotent hi Y) hz R hs hs1
    ((norm_tangent hd hi Y).trans hM)

end
end Capacity.Lower
