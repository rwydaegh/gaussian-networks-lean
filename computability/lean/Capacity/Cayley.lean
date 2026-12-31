import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! The rank-preserving perturbation in the lower bound of blocks.tex.
All norm estimates use the Euclidean operator norm. -/
namespace Capacity.Cayley

open Matrix
open scoped Matrix.Norms.L2Operator Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X D Z W : Matrix ι ι ℝ}

/-- The parameter X in this auxiliary transform includes the factor s/2. -/
def orth (X : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 + X) * (1 - X)⁻¹

def curve (D W : Matrix ι ι ℝ) (s : ℝ) : Matrix ι ι ℝ :=
  let U := orth ((s / 2) • W)
  U * D * Uᵀ

omit [DecidableEq ι] in
theorem generator (hD : Dᵀ = D) (hZ : Zᵀ = Z) :
    (Z * D - D * Z)ᵀ = -(Z * D - D * Z) := by
  simp [transpose_mul, hD, hZ]

theorem tangent (hD : D * D = D)
    (ht : D * Z * (1 - D) + (1 - D) * Z * D = Z) :
    (Z * D - D * Z) * D - D * (Z * D - D * Z) = Z := by
  calc
    _ = D * Z * (1 - D) + (1 - D) * Z * D := by
      rw [sub_mul, mul_sub D (Z * D), mul_assoc Z D D, ← mul_assoc D D Z, hD]
      simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
      abel
    _ = Z := ht

theorem denominator (h : Xᵀ = -X) : IsUnit (1 - X).det := by
  have he : (1 - X)ᵀ * (1 - X) = 1 + Xᴴ * X := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, h]
    noncomm_ring
  have hu := (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self X)).isUnit
  rw [← he, isUnit_iff_isUnit_det, det_mul, det_transpose] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem orthogonal (h : Xᵀ = -X) : (orth X)ᵀ * orth X = 1 := by
  have he : (1 + X)ᵀ * (1 + X) = (1 - X)ᵀ * (1 - X) := by
    rw [transpose_add, transpose_sub, transpose_one, h]
    noncomm_ring
  unfold orth
  rw [transpose_mul, mul_assoc, ← mul_assoc (1 + X)ᵀ, he,
      mul_assoc (1 - X)ᵀ, mul_nonsing_inv _ (denominator h), mul_one,
      ← transpose_mul, mul_nonsing_inv _ (denominator h), transpose_one]

omit [Fintype ι] [DecidableEq ι] in
theorem scaled_skew (h : Wᵀ = -W) (s : ℝ) : ((s / 2) • W)ᵀ = -((s / 2) • W) := by
  simp [h]

theorem projection (hW : Wᵀ = -W) (hd : Dᵀ = D) (hi : D * D = D) (s : ℝ) :
    (curve D W s)ᵀ = curve D W s ∧ curve D W s * curve D W s = curve D W s ∧
    (curve D W s).trace = D.trace := by
  let U := orth ((s / 2) • W)
  have hu : Uᵀ * U = 1 := orthogonal (scaled_skew hW s)
  change (U * D * Uᵀ)ᵀ = U * D * Uᵀ ∧ (U * D * Uᵀ) * (U * D * Uᵀ) = U * D * Uᵀ ∧ (U * D * Uᵀ).trace = D.trace
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, hd, ← mul_assoc]
  constructor
  · rw [mul_assoc, ← mul_assoc Uᵀ, ← mul_assoc Uᵀ, hu, one_mul, ← mul_assoc, mul_assoc U D D, hi]
  · rw [trace_mul_cycle, hu, one_mul]

theorem rank_curve (D : Matrix ι ι ℝ) (hW : Wᵀ = -W) (s : ℝ) :
    (curve D W s).rank = D.rank := by
  let U := orth ((s / 2) • W)
  have hu : Uᵀ * U = 1 := orthogonal (scaled_skew hW s)
  change (U * D * Uᵀ).rank = D.rank
  have he : Uᵀ * (U * D * Uᵀ) * U = D := by
    rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · calc
      D.rank = (Uᵀ * (U * D * Uᵀ) * U).rank := congrArg Matrix.rank he.symm
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private theorem norm_orth_le_one {U : Matrix ι ι ℝ} (h : Uᵀ * U = 1) : ‖U‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self U
  have hi := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_eq_transpose_of_trivial, h] at he
  rw [conjTranspose_one, one_mul] at hi
  have : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by nlinarith
  nlinarith

private theorem norm_trans (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

theorem inverse_norm (h : Xᵀ = -X) : ‖(1 - X)⁻¹‖ ≤ 1 := by
  have e : (2 : ℝ) • (1 - X)⁻¹ = orth X + 1 := by
    calc
      _ = ((1 + X) + (1 - X)) * (1 - X)⁻¹ := by
        rw [two_smul, show (1 + X) + (1 - X) = 1 + 1 by abel, add_mul, one_mul]
      _ = _ := by rw [add_mul, mul_nonsing_inv _ (denominator h), orth]
  have hi : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := norm_orth_le_one (by simp)
  have he := norm_add_le (orth X) (1 : Matrix ι ι ℝ)
  rw [← e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at he
  linarith [norm_orth_le_one (orthogonal h)]

theorem inverse_sub_one (h : Xᵀ = -X) : ‖(1 - X)⁻¹ - 1‖ ≤ ‖X‖ := by
  have he := mul_nonsing_inv _ (denominator h)
  rw [sub_mul, one_mul] at he
  have e : (1 - X)⁻¹ - 1 = X * (1 - X)⁻¹ := by
    calc
      _ = (1 - X)⁻¹ - ((1 - X)⁻¹ - X * (1 - X)⁻¹) := congrArg ((1 - X)⁻¹ - ·) he.symm
      _ = _ := by abel
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (inverse_norm h))

private theorem commute_inverse (h : Xᵀ = -X) : orth X = (1 - X)⁻¹ * (1 + X) := by
  have hl := mul_nonsing_inv _ (denominator h)
  have hr := nonsing_inv_mul _ (denominator h)
  rw [sub_mul, one_mul] at hl
  rw [mul_sub, mul_one] at hr
  rw [orth, add_mul, mul_add, one_mul, mul_one, sub_right_inj.mp (hl.trans hr.symm)]

/-- Exact, two-sided formula for the first variation. -/
theorem curve_sub (hW : Wᵀ = -W) (ht : W * D - D * W = Z) (s : ℝ) :
    curve D W s - D =
      (1 - (s / 2) • W)⁻¹ * (s • Z) * ((1 - (s / 2) • W)⁻¹)ᵀ := by
  let X := (s / 2) • W
  let R := (1 - X)⁻¹
  have h : Xᵀ = -X := scaled_skew hW s
  have hr : R * (1 - X) = 1 := nonsing_inv_mul _ (denominator h)
  have he : (1 + X) * D * (1 + X)ᵀ - (1 - X) * D * (1 - X)ᵀ = s • Z := by
    rw [transpose_add, transpose_sub, transpose_one, h]
    calc
      _ = (X * D - D * X) + (X * D - D * X) := by noncomm_ring
      _ = _ := by
        dsimp only [X]
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ht, ← add_smul, add_halves]
  change orth X * D * (orth X)ᵀ - D = R * (s • Z) * Rᵀ
  rw [← he, mul_sub, sub_mul, ← mul_assoc R ((1 + X) * D), ← mul_assoc R ((1 - X) * D),
    ← mul_assoc R (1 + X), ← mul_assoc R (1 - X), hr, one_mul,
    mul_assoc _ (1 - X)ᵀ, ← transpose_mul, hr, transpose_one, mul_one,
    mul_assoc _ (1 + X)ᵀ, ← transpose_mul, commute_inverse h]

private theorem sandwich_bound (h : Xᵀ = -X) (V : Matrix ι ι ℝ) :
    ‖(1 - X)⁻¹ * V * ((1 - X)⁻¹)ᵀ - V‖ ≤ 2 * ‖X‖ * ‖V‖ := by
  let R := (1 - X)⁻¹
  have ha : ‖R - 1‖ ≤ ‖X‖ := inverse_sub_one h
  have hb : ‖Rᵀ - 1‖ ≤ ‖X‖ := by
    rw [← transpose_one (n := ι) (α := ℝ), ← transpose_sub, norm_trans]
    exact ha
  have hc : ‖Rᵀ‖ ≤ 1 := (norm_trans R).le.trans (inverse_norm h)
  have he : R * V * Rᵀ - V = (R - 1) * V * Rᵀ + V * (Rᵀ - 1) := by noncomm_ring
  change ‖R * V * Rᵀ - V‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖(R - 1) * V * Rᵀ‖ ≤ ‖X‖ * ‖V‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ : ‖V * (Rᵀ - 1)‖ ≤ ‖V‖ * ‖X‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Global bound, uniform in the size of the matrices. -/
theorem remainder (hW : Wᵀ = -W) (ht : W * D - D * W = Z) (s : ℝ) :
    ‖curve D W s - D - s • Z‖ ≤ s ^ 2 * ‖W‖ * ‖Z‖ := by
  rw [curve_sub hW ht]
  refine (sandwich_bound (scaled_skew hW s) (s • Z)).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sq_abs s]
  ring

@[simp] theorem curve_zero (D W : Matrix ι ι ℝ) : curve D W 0 = D := by
  simp [curve, orth]

theorem derivative (hW : Wᵀ = -W) (ht : W * D - D * W = Z) :
    HasDerivAt (curve D W) Z 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hlim : Filter.Tendsto (fun s : ℝ => ‖s‖ * ‖W‖ * ‖Z‖) (𝓝 0) (𝓝 0) := by
    simpa using ((Filter.tendsto_id : Filter.Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).norm.mul_const ‖W‖).mul_const ‖Z‖
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with s hs
  simp only [zero_add, curve_zero]
  refine (remainder hW ht s).trans ?_
  calc
    _ = ‖s‖ * ‖W‖ * ‖Z‖ * ‖s‖ := by rw [Real.norm_eq_abs, ← sq_abs s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hs) (norm_nonneg _)

theorem orth_remainder (hW : Wᵀ = -W) (s : ℝ) :
    ‖orth ((s / 2) • W) - 1 - s • W‖ ≤ s ^ 2 * ‖W‖ ^ 2 / 2 := by
  let X := (s / 2) • W
  have h : Xᵀ = -X := scaled_skew hW s
  have he : orth X - 1 = (s • W) * (1 - X)⁻¹ := by
    calc
      _ = ((1 + X) - (1 - X)) * (1 - X)⁻¹ := by
        rw [sub_mul, mul_nonsing_inv _ (denominator h), orth]
      _ = _ := by
        rw [show (1 + X) - (1 - X) = X + X by abel]
        dsimp only [X]
        rw [← add_smul, add_halves]
  change ‖orth X - 1 - s • W‖ ≤ _
  rw [he, ← show (s • W) * ((1 - X)⁻¹ - 1) = (s • W) * (1 - X)⁻¹ - s • W by
    rw [mul_sub, mul_one]]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (inverse_sub_one h)
    (norm_nonneg _)).trans_eq ?_)
  dsimp only [X]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), ← sq_abs s]
  ring

/-- On tangent directions, the skew generator has the same singular values
as Z since right multiplication by a reflection takes Z to the generator. -/
theorem generator_norm (hd : Dᵀ = D) (hi : D * D = D)
    (ht : D * Z * (1 - D) + (1 - D) * Z * D = Z) :
    ‖Z * D - D * Z‖ = ‖Z‖ := by
  let S := D - (1 - D)
  have he : S * S = 1 := by
    dsimp only [S]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hi]
    abel
  have hn : ‖S‖ ≤ 1 := norm_orth_le_one (by
    have hs : Sᵀ = S := by simp [S, hd]
    rw [hs, he])
  have hg : Z * S = Z * D - D * Z := by
    calc
      _ = (D * Z * (1 - D) + (1 - D) * Z * D) * S := congrArg (· * S) ht.symm
      _ = _ := by
        dsimp only [S]
        simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_assoc, hi]
        abel
  rw [← hg]
  apply le_antisymm
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  · calc
      _ = ‖Z * S * S‖ := by rw [mul_assoc, he, mul_one]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)

/-- The lower-bound construction with no smallness condition on s.
The approximation constant depends only on the norm of the tangent. -/
theorem realize (hd : Dᵀ = D) (hi : D * D = D) (hz : Zᵀ = Z)
    (ht : D * Z * (1 - D) + (1 - D) * Z * D = Z) :
    ∃ P : ℝ → Matrix ι ι ℝ, P 0 = D ∧ HasDerivAt P Z 0 ∧
      ∀ s : ℝ, (P s)ᵀ = P s ∧ P s * P s = P s ∧
        (P s).trace = D.trace ∧ (P s).rank = D.rank ∧
        ‖P s - D - s • Z‖ ≤ s ^ 2 * ‖Z‖ ^ 2 := by
  have hw := generator hd hz
  have he := tangent hi ht
  refine ⟨curve D (Z * D - D * Z), curve_zero _ _, derivative hw he, fun s => ?_⟩
  obtain ⟨hs, hp, htr⟩ := projection hw hd hi s
  refine ⟨hs, hp, htr, rank_curve D hw s, (remainder hw he s).trans_eq ?_⟩
  rw [generator_norm hd hi ht, mul_assoc, sq ‖Z‖]

end
end Capacity.Cayley
