import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Tangent projection and the upper perturbation estimate in blocks.tex.
The norm on matrices is the Euclidean operator norm. -/
namespace Capacity.Tangent

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {P A D B R X : Matrix ι ι ℝ}

def frobSq (X : Matrix ι ι ℝ) : ℝ := (Xᵀ * X).trace

def comm (A X : Matrix ι ι ℝ) := A * X - X * A

private def column (X : Matrix ι ι ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm (fun j => X j i)

private theorem inner_trace (X Y : Matrix ι ι ℝ) :
    (Xᵀ * Y).trace = ∑ i, ⟪column X i, column Y i⟫ := by
  simp only [trace, diag_apply, PiLp.inner_apply, Real.inner_apply]
  rfl

private theorem columns (X : Matrix ι ι ℝ) :
    frobSq X = ∑ i, ‖column X i‖ ^ 2 := by
  simp only [frobSq, inner_trace, real_inner_self_eq_norm_sq]

theorem nonneg (X : Matrix ι ι ℝ) : 0 ≤ frobSq X := by
  rw [columns]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

variable [DecidableEq ι]

theorem quadratic_trace (B X : Matrix ι ι ℝ) :
    |(Xᵀ * (B * X)).trace| ≤ ‖B‖ * frobSq X := by
  rw [inner_trace, columns, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : ‖column (B * X) i‖ ≤ ‖B‖ * ‖column X i‖ := B.l2_opNorm_mulVec (column X i)
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem frob_mul_le (B X : Matrix ι ι ℝ) :
    frobSq (B * X) ≤ ‖B‖ ^ 2 * frobSq X := by
  rw [columns, columns, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  have h : ‖column (B * X) i‖ ≤ ‖B‖ * ‖column X i‖ := B.l2_opNorm_mulVec (column X i)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2


def tangent (D X : Matrix ι ι ℝ) := D * X * (1 - D) + (1 - D) * X * D

theorem symm (hd : Dᵀ = D) (hx : Xᵀ = X) :
    (tangent D X)ᵀ = tangent D X := by
  simp only [tangent, transpose_add, transpose_mul, transpose_sub, transpose_one, hd, hx,
    mul_assoc, add_comm]

theorem tangent_eq (hi : D * D = D) (X : Matrix ι ι ℝ) :
    D * tangent D X + tangent D X * D = tangent D X := by
  have h₁ : D * (1 - D) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  have h₂ : (1 - D) * D = 0 := by rw [sub_mul, one_mul, hi, sub_self]
  unfold tangent
  rw [mul_add, add_mul, ← mul_assoc D (D * X), ← mul_assoc D D, hi,
    ← mul_assoc D ((1 - D) * X), ← mul_assoc D (1 - D), h₁,
    mul_assoc (D * X), h₂, mul_assoc ((1 - D) * X), hi]
  simp

theorem fixed (h : D * X + X * D = X) (hi : D * D = D) : tangent D X = X := by
  have hz : D * X * D = 0 := by
    have e := congrArg (fun Y => D * Y) h
    rw [mul_add, ← mul_assoc D D, hi, ← mul_assoc] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  simp only [tangent, mul_sub, sub_mul, mul_one, one_mul, hz, sub_zero, h]

theorem idempotent (hi : D * D = D) (X : Matrix ι ι ℝ) :
    tangent D (tangent D X) = tangent D X := fixed (tangent_eq hi X) hi

theorem selfAdjoint (hd : Dᵀ = D) (X Y : Matrix ι ι ℝ) :
    ((tangent D X)ᵀ * Y).trace = (Xᵀ * tangent D Y).trace := by
  simp only [tangent, transpose_add, transpose_mul, transpose_sub, transpose_one, hd,
    add_mul, mul_add, trace_add, mul_assoc]
  congr 1
  · rw [trace_mul_comm (1 - D), mul_assoc, mul_assoc]
  · rw [trace_mul_comm D, mul_assoc, mul_assoc]

theorem contraction (hd : Dᵀ = D) (hi : D * D = D) (X : Matrix ι ι ℝ) :
    frobSq (tangent D X) ≤ frobSq X := by
  have h := nonneg (X - tangent D X)
  simp only [frobSq, transpose_sub, sub_mul, mul_sub, trace_sub, selfAdjoint hd,
    idempotent hi] at h ⊢
  linarith

theorem remainder (hp : P * P = P) (hi : D * D = D) :
    (P - D) - tangent D (P - D) = (1 - 2 * D) * (P - D) ^ 2 := by
  have e : (P - D) ^ 2 = (P - D) - D * (P - D) - (P - D) * D := by
    rw [pow_two, sub_mul, mul_sub P, hp, mul_sub D, hi, sub_mul, hi]
    abel
  rw [e]
  unfold tangent
  simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, two_mul, add_mul, hi]
  abel

theorem commute (ha : A * D = D * A) (P : Matrix ι ι ℝ) :
    comm A (tangent D (P - D)) = tangent D (comm A P) := by
  have h : A * (1 - D) = (1 - D) * A := by rw [mul_sub, sub_mul, mul_one, one_mul, ha]
  have f (U V Y : Matrix ι ι ℝ) (hu : A * U = U * A) (hv : A * V = V * A) :
      comm A (U * Y * V) = U * comm A Y * V := by
    unfold comm
    rw [← mul_assoc A, ← mul_assoc A, hu, mul_assoc (U * Y), ← hv]
    noncomm_ring
  have e : comm A (P - D) = comm A P := by
    simp only [comm, mul_sub, sub_mul, ha]
    abel
  unfold tangent
  rw [show ∀ U V, comm A (U + V) = comm A U + comm A V from
    fun U V => by unfold comm; noncomm_ring, f _ _ _ ha h, f _ _ _ h ha, e]

theorem comm_contraction (hd : Dᵀ = D) (hi : D * D = D) (ha : A * D = D * A)
    (P : Matrix ι ι ℝ) :
    frobSq (comm A (tangent D (P - D))) ≤ frobSq (comm A P) := by
  rw [commute ha]
  exact contraction hd hi _

theorem reflection (hd : Dᵀ = D) (hi : D * D = D) :
    (1 - 2 * D)ᵀ * (1 - 2 * D) = 1 := by
  simp only [two_mul, transpose_sub, transpose_one, transpose_add, hd, sub_mul, mul_sub,
    mul_add, add_mul, one_mul, mul_one, hi]
  abel

theorem trace_remainder (hP : Pᵀ = P) (hp : P * P = P) (hd : Dᵀ = D) (hi : D * D = D)
    (B : Matrix ι ι ℝ) :
    |(B * ((P - D) - tangent D (P - D))).trace| ≤ ‖B‖ * frobSq (P - D) := by
  let U := 1 - 2 * D
  have hu : Uᵀ * U = 1 := reflection hd hi
  have hn : ‖U‖ ≤ 1 := by
    have e := l2_opNorm_conjTranspose_mul_self U
    have i := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
    rw [conjTranspose_eq_transpose_of_trivial, hu] at e
    rw [conjTranspose_one, one_mul] at i
    have : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by nlinarith
    nlinarith
  have h := quadratic_trace (B * U) (P - D)
  rw [transpose_sub, hP, hd, trace_mul_comm (P - D)] at h
  rw [remainder hp hi, pow_two, ← mul_assoc B, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ((norm_mul_le B U).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)) (nonneg _))

theorem frob_op (R : Matrix ι ι ℝ) :
    frobSq R ≤ ‖R‖ ^ 2 * (Fintype.card ι : ℝ) := by
  simpa only [mul_one, frobSq, transpose_one, trace_one] using
    frob_mul_le R (1 : Matrix ι ι ℝ)

theorem trace_linear (R X : Matrix ι ι ℝ) (s : ℝ) :
    2 * s * (R * X).trace ≤ frobSq X + s ^ 2 * (‖R‖ ^ 2 * (Fintype.card ι : ℝ)) := by
  have h := nonneg (X - s • Rᵀ)
  have he : (Xᵀ * Rᵀ).trace = (R * X).trace := by rw [trace_transpose_mul, trace_mul_comm]
  have hi := mul_le_mul_of_nonneg_left (frob_op R) (sq_nonneg s)
  simp only [frobSq, transpose_sub, transpose_smul, transpose_transpose, sub_mul,
    mul_sub, smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, he,
    trace_mul_comm R Rᵀ] at h hi ⊢
  linarith

theorem penalty (hA : Aᵀ = A) (hP : Pᵀ = P) (hp : P * P = P) :
    frobSq (P * A * (1 - P)) = frobSq (comm A P) / 2 := by
  let Y := P * A * (1 - P)
  have hc : comm A P = Yᵀ - Y := by
    simp only [Y, comm, transpose_mul, transpose_sub, transpose_one, hA, hP]
    noncomm_ring
  have hz : Y * Y = 0 := by
    have e : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    unfold Y
    rw [← mul_assoc, ← mul_assoc, mul_assoc (P * A) (1 - P), e, mul_zero, zero_mul,
      zero_mul]
  have ht : Yᵀ * Yᵀ = 0 := by rw [← transpose_mul, hz, transpose_zero]
  rw [hc]
  change frobSq Y = _
  simp only [frobSq, transpose_sub, transpose_transpose, sub_mul, mul_sub,
    hz, ht, trace_sub, trace_zero, trace_mul_comm Y Yᵀ]
  ring

def objective (A B R P : Matrix ι ι ℝ) (s : ℝ) :=
  s * (B * P).trace - frobSq (P * A * (1 - P)) + s ^ 2 * (R * P).trace

/-- After rounding to D, a squared distance of at most C n s² gives a cubic error.
The linear term in R is estimated by Young's inequality at scale s. -/
theorem objective_upper (hA : Aᵀ = A) (hP : Pᵀ = P) (hp : P * P = P)
    (hd : Dᵀ = D) (hi : D * D = D) (ha : A * D = D * A)
    (hb : (B * D).trace = 0) (R : Matrix ι ι ℝ) {s C : ℝ} (hs : 0 ≤ s)
    (he : frobSq (P - D) ≤ C * (Fintype.card ι : ℝ) * s ^ 2) :
    let T := tangent D (P - D)
    objective A B R P s ≤
      s * (B * T).trace - frobSq (comm A T) / 2 + s ^ 2 * (R * D).trace +
      (‖B‖ * C + (C + ‖R‖ ^ 2) / 2) * (Fintype.card ι : ℝ) * s ^ 3 := by
  have h₁ := (le_abs_self _).trans ((trace_remainder hP hp hd hi B).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg B)))
  rw [mul_sub, mul_sub, trace_sub, trace_sub, hb] at h₁
  have h₂ := (trace_linear R (P - D) s).trans (add_le_add_left he _)
  rw [mul_sub, trace_sub] at h₂
  unfold objective
  rw [penalty hA hP hp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left h₂ hs,
    comm_contraction hd hi ha P]

theorem trace_projection (hP : Pᵀ = P) (hp : P * P = P) (R : Matrix ι ι ℝ) :
    |(R * P).trace| ≤ ‖R‖ * (Fintype.card ι : ℝ) := by
  have h := nonneg (1 - P)
  simp only [frobSq, transpose_sub, transpose_one, hP, sub_mul, mul_sub, one_mul, mul_one,
    hp, sub_self, sub_zero, trace_sub, trace_one] at h
  have ht := quadratic_trace R P
  rw [hP, trace_mul_comm P, mul_assoc, hp, frobSq, hP, hp] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (norm_nonneg _))

/-- X is the off-diagonal part of P. The hypotheses on X express that B
has zero diagonal blocks and that distinct eigenvalues of A are spaced by at least one. -/
theorem mass_upper (hA : Aᵀ = A) (hP : Pᵀ = P) (hp : P * P = P)
    (hb : (B * P).trace = (B * X).trace) (hx : frobSq X ≤ frobSq (comm A P))
    {s : ℝ} (hv : 0 ≤ objective A B R P s) :
    frobSq X ≤ (4 * ‖B‖ ^ 2 + 4 * ‖R‖) * (Fintype.card ι : ℝ) * s ^ 2 := by
  have h := trace_linear B X (2 * s)
  have hr := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (trace_projection hP hp R))
    (sq_nonneg s)
  rw [objective, penalty hA hP hp, hb] at hv
  linarith only [hv, hx, hr, h]

/-- K has off-diagonal blocks bᵢⱼ above the diagonal and -bᵢⱼᵀ below it.
Writing B = [K,A] absorbs the eigenvalue spacing in the linear term. -/
theorem complete_square (hd : Dᵀ = D) (hi : D * D = D) (ha : A * D = D * A)
    (K P : Matrix ι ι ℝ) (s : ℝ) :
    let T := tangent D (P - D)
    s * (comm K A * T).trace - frobSq (comm A T) / 2 =
      (s ^ 2 * frobSq (tangent D Kᵀ) -
       frobSq (comm A T - s • tangent D Kᵀ)) / 2 := by
  let T := tangent D (P - D)
  let Y := comm A T
  let Z := tangent D Kᵀ
  have e : tangent D Y = Y := by
    unfold Y T
    rw [commute ha, idempotent hi]
  have h : (Zᵀ * Y).trace = (comm K A * T).trace := by
    unfold Z
    rw [selfAdjoint hd, e, transpose_transpose]
    unfold Y comm
    rw [sub_mul, trace_sub, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc,
      trace_mul_cycle K T A]
  have ht : (Yᵀ * Z).trace = (Zᵀ * Y).trace := by
    rw [← trace_transpose (Yᵀ * Z), transpose_mul, transpose_transpose]
  change s * (comm K A * T).trace - frobSq Y / 2 =
      (s ^ 2 * frobSq Z - frobSq (Y - s • Z)) / 2
  simp only [frobSq, transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, ht, h]
  ring

omit [DecidableEq ι] in
private theorem diag_nonnegative (hP : Pᵀ = P) (hp : P * P = P) (i : ι) :
    0 ≤ P i i := by
  have h := posSemidef_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hp] at h
  exact h.diag_nonneg

private def rounded (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

private theorem round_diagonal (a : ι → ℝ) (hP : Pᵀ = P) (hp : P * P = P) :
    (diagonal (rounded ∘ a)).trace -
      2 * (diagonal a * diagonal (rounded ∘ a)).trace ≤
    P.trace - 2 * (diagonal a * P).trace := by
  simp only [trace, diag_apply, diagonal_mul, diagonal_apply_eq, Function.comp_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlo := diag_nonnegative hP hp i
  have hhi := diag_nonnegative (P := 1 - P) (by simp [hP])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]) i
  rw [Matrix.sub_apply, one_apply_eq] at hhi
  unfold rounded
  split
  · nlinarith
  · nlinarith

private theorem comm_diagonal {a : ι → ℝ} (h : A * diagonal a = diagonal a * A)
    (f : ℝ → ℝ) : A * diagonal (f ∘ a) = diagonal (f ∘ a) * A := by
  ext i j
  have e := congrArg (fun M : Matrix ι ι ℝ => M i j) h
  simp only [mul_diagonal, diagonal_mul, Function.comp_apply] at e ⊢
  by_cases hx : A i j = 0
  · simp [hx]
  · rw [mul_comm (a i)] at e
    rw [mul_left_cancel₀ hx e, mul_comm]

/-- Rounding H in an orthonormal eigenbasis minimizes the distance to H among
projections and preserves commutation with A. The comparison works even when
the competing projection P does not commute with A. -/
theorem round_projection {H : Matrix ι ι ℝ} (hh : Hᵀ = H) (ha : A * H = H * A)
    (hP : Pᵀ = P) (hp : P * P = P) :
    ∃ D : Matrix ι ι ℝ, Dᵀ = D ∧ D * D = D ∧ A * D = D * A ∧
      D.trace - 2 * (H * D).trace ≤ P.trace - 2 * (H * P).trace := by
  have h : H.IsHermitian := isHermitian_iff_isSymm.mpr hh
  let e := Unitary.conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)
  let a : ι → ℝ := RCLike.ofReal ∘ h.eigenvalues
  have he : e H = diagonal a := h.conjStarAlgAut_star_eigenvectorUnitary
  have ht (M : Matrix ι ι ℝ) : (e M).trace = M.trace := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have hs (M : Matrix ι ι ℝ) : e Mᵀ = (e M)ᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (map_star e M)
  let D := e.symm (diagonal (rounded ∘ a))
  have hd : e D = diagonal (rounded ∘ a) := e.apply_symm_apply _
  have inj : Function.Injective e := e.injective
  refine ⟨D, inj ?_, inj ?_, inj ?_, ?_⟩
  · rw [hs, hd, diagonal_transpose]
  · rw [map_mul, hd, diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply, rounded]
    split <;> simp
  · rw [map_mul, map_mul, hd]
    apply comm_diagonal
    rw [← he, ← map_mul, ← map_mul, ha]
  · rw [← ht D, ← ht (H * D), ← ht P, ← ht (H * P), map_mul, map_mul, he, hd]
    exact round_diagonal a (by rw [← hs, hP]) (by rw [← map_mul, hp])

/-- Keep the diagonal blocks for the level sets of a. -/
def compress (a : ι → ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if a i = a j then P i j else 0

omit [DecidableEq ι] [Fintype ι] in
private theorem compress_symm (a : ι → ℝ) (hP : Pᵀ = P) :
    (compress a P)ᵀ = compress a P := by
  ext i j
  have e : P j i = P i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hP
  simp only [compress, transpose_apply, of_apply, e, eq_comm]

private theorem compress_comm (a : ι → ℝ) (P : Matrix ι ι ℝ) :
    diagonal a * compress a P = compress a P * diagonal a := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [compress, of_apply]
  split <;> simp_all [mul_comm]

private theorem compress_trace {a : ι → ℝ} (P : Matrix ι ι ℝ)
    (h : diagonal a * D = D * diagonal a) :
    (compress a P * D).trace = (P * D).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, compress, of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · rename_i hn
    have e := congrArg (fun M : Matrix ι ι ℝ => M j i) h
    simp only [diagonal_mul, mul_diagonal] at e
    rw [mul_comm (D j i)] at e
    have hz : D j i = 0 := by
      by_contra hm
      exact hn (mul_right_cancel₀ hm e).symm
    rw [hz, mul_zero, mul_zero]

theorem compression_mass {a : ι → ℝ} (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j) ^ 2)
    (P : Matrix ι ι ℝ) :
    frobSq (P - compress a P) ≤ frobSq (comm (diagonal a) P) := by
  simp only [frobSq, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [comm, Matrix.sub_apply, compress, of_apply, diagonal_mul, mul_diagonal]
  split
  · rw [sub_self, zero_mul]
    exact mul_self_nonneg _
  · rename_i hn
    have h := mul_le_mul_of_nonneg_right (gap j i hn) (sq_nonneg (P j i))
    nlinarith only [h]

theorem rounding (a : ι → ℝ) (hP : Pᵀ = P) (hp : P * P = P) :
    ∃ D : Matrix ι ι ℝ, Dᵀ = D ∧ D * D = D ∧ diagonal a * D = D * diagonal a ∧
      frobSq (P - D) ≤ 2 * frobSq (P - compress a P) := by
  have hh := compress_symm a hP
  have ha := compress_comm a P
  obtain ⟨D, hd, hi, hc, h⟩ := round_projection hh ha hP hp
  refine ⟨D, hd, hi, hc, ?_⟩
  rw [compress_trace P hc, trace_mul_comm (compress a P)] at h
  simp only [frobSq, transpose_sub, hP, hd, hh, sub_mul, mul_sub, hp, hi, trace_sub,
    trace_mul_comm D P, compress_trace P ha, trace_mul_comm (compress a P) P]
  linarith

omit [DecidableEq ι] in
theorem trace_comm_zero (ha : A * D = D * A) (K : Matrix ι ι ℝ) :
    (comm K A * D).trace = 0 := by
  rw [comm, sub_mul, trace_sub, mul_assoc K A D, ha,
    ← mul_assoc, trace_mul_cycle K D A, sub_self]

def upperConstant (B R : Matrix ι ι ℝ) : ℝ :=
  let C := 2 * (4 * ‖B‖ ^ 2 + 4 * ‖R‖)
  ‖B‖ * C + (C + ‖R‖ ^ 2) / 2

/-- The upper half of the perturbation lemma in matrix form. The level sets
of a give the blocks. K encodes the unweighted couplings, and B = [K,A].
The constant depends only on the two operator norms of B and R. -/
theorem perturb_upper {a : ι → ℝ} (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j) ^ 2)
    (hP : Pᵀ = P) (hp : P * P = P) (K R : Matrix ι ι ℝ) {s : ℝ} (hs : 0 ≤ s) :
    let A := diagonal a
    let B := comm K A
    ∃ D : Matrix ι ι ℝ, Dᵀ = D ∧ D * D = D ∧ A * D = D * A ∧
      objective A B R P s ≤ s ^ 2 * ((R * D).trace + frobSq (tangent D Kᵀ) / 2) +
        upperConstant B R * (Fintype.card ι : ℝ) * s ^ 3 := by
  let A := diagonal a
  let B := comm K A
  by_cases hv : 0 ≤ objective A B R P s
  · obtain ⟨D, hd, hi, ha, he⟩ := rounding a hP hp
    have hb : (B * P).trace = (B * (P - compress a P)).trace := by
      rw [mul_sub, trace_sub, trace_comm_zero (compress_comm a P) K, sub_zero]
    have hm := mass_upper (diagonal_transpose a) hP hp hb (compression_mass gap P) hv
    let C := 2 * (4 * ‖B‖ ^ 2 + 4 * ‖R‖)
    have hdist : frobSq (P - D) ≤ C * (Fintype.card ι : ℝ) * s ^ 2 := by
      unfold C
      linarith only [he, hm]
    refine ⟨D, hd, hi, ha, ?_⟩
    have hu := objective_upper (diagonal_transpose a) hP hp hd hi ha
      (trace_comm_zero ha K) R hs hdist
    let T := tangent D (P - D)
    have hn := nonneg (comm A T - s • tangent D Kᵀ)
    have hc := complete_square hd hi ha K P s
    dsimp only [upperConstant, T, C, B, A] at hn hu hc ⊢
    linarith only [hu, hn, hc]
  · refine ⟨0, transpose_zero, mul_zero _, by rw [mul_zero, zero_mul], ?_⟩
    apply (le_of_not_ge hv).trans
    simp only [mul_zero, trace_zero, tangent, zero_mul, add_zero, frobSq, transpose_zero,
      zero_div, upperConstant]
    positivity

/-- For block diagonal D this identifies the tangent coefficient with the
sum of squared edge discrepancies, counting both orientations. -/
theorem tangent_edge (hd : Dᵀ = D) (hi : D * D = D) (K : Matrix ι ι ℝ) :
    frobSq (tangent D Kᵀ) = frobSq (comm D K) := by
  have he : tangent D Kᵀ = (1 - 2 * D) * (comm D K)ᵀ := by
    unfold tangent comm
    rw [transpose_sub, transpose_mul, transpose_mul, hd, two_mul]
    simp only [mul_sub, sub_mul, add_mul, one_mul, mul_one, ← mul_assoc, hi]
    abel
  rw [he, frobSq, transpose_mul, mul_assoc, ← mul_assoc (1 - 2 * D)ᵀ,
    reflection hd hi, one_mul, transpose_transpose, trace_mul_comm]
  rfl

end
end Capacity.Tangent
