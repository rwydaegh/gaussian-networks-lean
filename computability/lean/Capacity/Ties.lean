import Capacity.Edges
import Capacity.Tangent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Trace

/-! The finite copy and complement construction in the first lemma of blocks.tex. -/

namespace Capacity.Ties

open Matrix Edge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype J]

/-- A positive sign selects a complement, and a negative sign selects a copy. -/
def sign (positive : Bool) : ℝ := if positive then 1 else -1

/-- The selected endpoint of a signed edge. -/
def endpoint (positive : Bool) (X Y : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if positive then Y else X

/-- The field and edge terms for a single signed coupling. -/
def signedEdge (P M Z : Matrix ι ι ℝ) (positive : Bool) : ℝ :=
  edgeSq P (-M) Z + sign positive * tau (P * M * Mᵀ) - tau (Z * Mᵀ * M)

/-- The single-projection objective with its constant term. -/
def objective (a : ℝ) (U P : Matrix ι ι ℝ) (M : J → Matrix ι ι ℝ)
    (positive : J → Bool) : ℝ :=
  a + tau (U * P) + ∑ j, 2 * sign (positive j) * tau (P * M j * P * (M j)ᵀ)

/-- The central tie followed by the two ties for each additional copy. -/
def tieError (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) : ℝ :=
  sqNorm (P + Y₀ - 1) + ∑ j, (sqNorm (Y₀ + X j - 1) + sqNorm (X j + Y j - 1))

/-- The actual field and edge sum of the construction. -/
def sigma (μ : ℝ) (U P Y₀ : Matrix ι ι ℝ) (X Y M : J → Matrix ι ι ℝ)
    (positive : J → Bool) : ℝ :=
  tau (U * P) + edgeSq P ((-μ) • 1) Y₀ +
    ∑ j, (edgeSq Y₀ ((-μ) • 1) (X j) + edgeSq (X j) ((-μ) • 1) (Y j) +
      signedEdge P (M j) (endpoint (positive j) (X j) (Y j)) (positive j))

/-- The target for the block objective. -/
def baseline (J : Type*) [Fintype J] (a μ : ℝ) : ℝ :=
  (2 * (Fintype.card J : ℝ) + 1) * μ ^ 2 - a

omit [DecidableEq ι] [Nonempty ι] in
private theorem sq_nonneg' (A : Matrix ι ι ℝ) : 0 ≤ sqNorm A :=
  div_nonneg (Tangent.nonneg A) (Nat.cast_nonneg _)

omit [Nonempty ι] in
theorem tieError_nonneg (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) :
    0 ≤ tieError P Y₀ X Y := by
  exact add_nonneg (sq_nonneg' _) (Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg' _) (sq_nonneg' _))

omit [DecidableEq ι] [Nonempty ι] in
private theorem sq_entries (A : Matrix ι ι ℝ) :
    sqNorm A = (∑ i, ∑ k, A k i ^ 2) / (Fintype.card ι : ℝ) := by
  simp only [sqNorm, tau, trace, diag_apply, Matrix.mul_apply, transpose_apply, pow_two]

omit [DecidableEq ι] [Nonempty ι] in
private theorem sq_three (A B C : Matrix ι ι ℝ) :
    sqNorm (C - B + A) ≤ 3 * (sqNorm A + sqNorm B + sqNorm C) := by
  simp only [sq_entries, ← add_div, ← mul_div_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  simp only [Matrix.add_apply, Matrix.sub_apply]
  nlinarith [sq_nonneg (A k i + B k i), sq_nonneg (C k i + B k i),
    sq_nonneg (A k i - C k i)]

omit [DecidableEq ι] [Nonempty ι] in
private theorem sq_neg' (A : Matrix ι ι ℝ) : sqNorm (-A) = sqNorm A := by
  simp [sqNorm]

omit [Nonempty ι] in
/-- Each endpoint error is bounded by the three tie errors along its path. -/
theorem copy_errors (P Y₀ : Matrix ι ι ℝ) (X Y : J → Matrix ι ι ℝ) (j : J) :
    max (sqNorm (X j - P)) (sqNorm (Y j - (1 - P))) ≤ 3 * tieError P Y₀ X Y := by
  let A := P + Y₀ - 1
  let B := Y₀ + X j - 1
  let C := X j + Y j - 1
  have hsum : sqNorm B + sqNorm C ≤
      ∑ i, (sqNorm (Y₀ + X i - 1) + sqNorm (X i + Y i - 1)) :=
    Finset.single_le_sum (f := fun i => sqNorm (Y₀ + X i - 1) + sqNorm (X i + Y i - 1))
      (fun i _ => add_nonneg (sq_nonneg' _) (sq_nonneg' _)) (Finset.mem_univ j)
  have he : sqNorm A + sqNorm B + sqNorm C ≤ tieError P Y₀ X Y := by
    unfold tieError
    change _ ≤ sqNorm A + _
    linarith
  have hx : X j - P = 0 - A + B := by dsimp [A, B]; abel
  have hy : Y j - (1 - P) = C - B + A := by dsimp [A, B, C]; abel
  rw [max_le_iff, hx, hy]
  constructor
  · have h := sq_three B A (0 : Matrix ι ι ℝ)
    have hzero : sqNorm (0 : Matrix ι ι ℝ) = 0 := by simp [sqNorm, tau]
    rw [hzero, add_zero] at h
    linarith [sq_nonneg' C]
  · exact (sq_three A B C).trans (mul_le_mul_of_nonneg_left he (by norm_num))

private theorem sigma_expand (μ : ℝ) (U P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool) (hP : IsProjection P)
    (hY₀ : IsProjection Y₀) (hX : ∀ j, IsProjection (X j)) (hY : ∀ j, IsProjection (Y j)) :
    sigma μ U P Y₀ X Y M positive =
      baseline J 0 μ + tau (U * P) +
        (∑ j, signedEdge P (M j) (endpoint (positive j) (X j) (Y j)) (positive j)) -
        μ ^ 2 * tieError P Y₀ X Y := by
  unfold sigma baseline tieError
  rw [tie_edge P Y₀ hP hY₀]
  simp_rw [tie_edge Y₀ _ hY₀ (hX _), tie_edge _ _ (hX _) (hY _)]
  simp_rw [show ∀ x y z : ℝ, μ ^ 2 * (1 - x) + μ ^ 2 * (1 - y) + z =
    (2 * μ ^ 2 - μ ^ 2 * (x + y)) + z from fun x y z => by ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The complementary tuple attains the exact signed objective plus its baseline. -/
theorem sigma_exact (μ a : ℝ) (U P : Matrix ι ι ℝ)
    (M : J → Matrix ι ι ℝ) (positive : J → Bool) (hP : IsProjection P) :
    sigma μ U P (1 - P) (fun _ => P) (fun _ => 1 - P) M positive =
      baseline J a μ + objective a U P M positive := by
  rw [sigma_expand μ U P (1 - P) _ _ M positive hP (complement_projection P hP)
    (fun _ => hP) (fun _ => complement_projection P hP)]
  have he : tieError P (1 - P) (fun _ : J => P) (fun _ => 1 - P) = 0 := by
    simp [tieError, sqNorm, tau]
  rw [he]
  have hs (j : J) : signedEdge P (M j) (endpoint (positive j) P (1 - P)) (positive j) =
      2 * sign (positive j) * tau (P * M j * P * (M j)ᵀ) := by
    cases h : positive j
    · simpa [signedEdge, endpoint, h, sign, sub_eq_add_neg] using negative_edge P (M j) hP
    · simpa [signedEdge, endpoint, h, sign] using positive_edge P (M j) hP
  simp_rw [hs]
  unfold objective baseline
  ring

omit [Nonempty ι] in
/-- The exact complementary tuple has total trace equal to half its dimension. -/
theorem exact_trace (P : Matrix ι ι ℝ) :
    P.trace + (1 - P).trace + (∑ _ : J, (P.trace + (1 - P).trace)) =
      ((2 * (Fintype.card J : ℝ) + 2) * (Fintype.card ι : ℝ)) / 2 := by
  have h : P.trace + (1 - P).trace = (Fintype.card ι : ℝ) := by
    rw [trace_sub, trace_one]
    ring
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Nonempty ι] in
private theorem trace_eq_rank (P : Matrix ι ι ℝ) (hP : IsProjection P) :
    P.trace = (P.rank : ℝ) := by
  have he : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP.2]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').2 he
  rw [Matrix.rank, ← Matrix.toLin'_apply' P]
  simpa only [Matrix.trace_toLin'_eq] using hp.trace

omit [Nonempty ι] in
/-- Each complementary pair contributes exactly the rank of one identity block. -/
theorem exact_rank (P : Matrix ι ι ℝ) (hP : IsProjection P) :
    P.rank + (1 - P).rank + (∑ _ : J, (P.rank + (1 - P).rank)) =
      (Fintype.card J + 1) * Fintype.card ι := by
  have h := exact_trace (J := J) P
  rw [trace_eq_rank P hP, trace_eq_rank _ (complement_projection P hP)] at h
  have hr : ((2 * (Fintype.card J : ℝ) + 2) * (Fintype.card ι : ℝ)) / 2 =
      ((Fintype.card J : ℝ) + 1) * (Fintype.card ι : ℝ) := by ring
  rw [hr] at h
  exact_mod_cast h

omit [DecidableEq ι] [Nonempty ι] in
private theorem normalized_cauchy_schwarz (A B : Matrix ι ι ℝ) :
    tau (Aᵀ * B) ≤ Real.sqrt (sqNorm A) * Real.sqrt (sqNorm B) := by
  rw [← Real.sqrt_mul (sq_nonneg' A)]
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => A p.2 p.1) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  simp only [tau, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq_entries, div_pow]
  rw [div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

private theorem projected_coupling_sq (P M : Matrix ι ι ℝ) (hP : IsProjection P) :
    sqNorm (Mᵀ * P * M) ≤ ‖M‖ ^ 4 := by
  have hnormP : ‖P‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self P
    rw [conjTranspose_eq_transpose_of_trivial, hP.1, hP.2] at h
    nlinarith [norm_nonneg P]
  have hnormM : ‖Mᵀ‖ = ‖M‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hnorm : ‖Mᵀ * P * M‖ ≤ ‖M‖ ^ 2 := by
    calc
      ‖Mᵀ * P * M‖ ≤ ‖Mᵀ * P‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ (‖Mᵀ‖ * ‖P‖) * ‖M‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖M‖ ^ 2 := by
        rw [hnormM, pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (norm_nonneg _) hnormP) (norm_nonneg _)
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).2
  calc
    Tangent.frobSq (Mᵀ * P * M) ≤ ‖Mᵀ * P * M‖ ^ 2 * (Fintype.card ι : ℝ) :=
      Tangent.frob_op _
    _ ≤ ‖M‖ ^ 4 * (Fintype.card ι : ℝ) := by
      rw [show ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hc.le

private theorem signed_edge_upper (P M Z : Matrix ι ι ℝ) (b : Bool)
    (hP : IsProjection P) (hZ : IsProjection Z) (E : ℝ)
    (hE : sqNorm (endpoint b P (1 - P) - Z) ≤ E) :
    signedEdge P M Z b ≤ 2 * sign b * tau (P * M * P * Mᵀ) + 2 * ‖M‖ ^ 2 * Real.sqrt E := by
  let Z₀ := endpoint b P (1 - P)
  have hZ₀ : IsProjection Z₀ := by
    cases b
    · exact hP
    · exact complement_projection P hP
  have hbase : signedEdge P M Z₀ b = 2 * sign b * tau (P * M * P * Mᵀ) := by
    cases b
    · simpa [Z₀, signedEdge, endpoint, sign, sub_eq_add_neg] using negative_edge P M hP
    · simpa [Z₀, signedEdge, endpoint, sign] using positive_edge P M hP
  have hexp (V : Matrix ι ι ℝ) (hV : IsProjection V) :=
    corrected_edge P M V hP hV (sign b)
  rw [← hbase]
  have hdiff : signedEdge P M Z b - signedEdge P M Z₀ b =
      2 * tau ((Mᵀ * P * M)ᵀ * (Z₀ - Z)) := by
    unfold signedEdge
    rw [hexp Z hZ, hexp Z₀ hZ₀]
    simp only [transpose_mul, transpose_transpose, hP.1, mul_sub, tau, trace_sub]
    have htrace (V : Matrix ι ι ℝ) :
        (P * M * V * Mᵀ).trace = ((Mᵀ * (P * M)) * V).trace := by
      rw [trace_mul_comm (P * M * V) Mᵀ]
      simp only [mul_assoc]
    rw [htrace Z, htrace Z₀]
    ring
  have hc := normalized_cauchy_schwarz (Mᵀ * P * M) (Z₀ - Z)
  have hm := Real.sqrt_le_sqrt (projected_coupling_sq P M hP)
  rw [show ‖M‖ ^ 4 = (‖M‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at hm
  have h := hc.trans (mul_le_mul hm (Real.sqrt_le_sqrt hE)
    (Real.sqrt_nonneg _) (sq_nonneg _))
  linarith

/-- The coefficient of the square root of the total tie error. -/
def slope (M : J → Matrix ι ι ℝ) : ℝ := 2 * Real.sqrt 3 * ∑ j, ‖M j‖ ^ 2

/-- Before completing the square, the only loss is linear in the tie error norm. -/
theorem sigma_with_error (μ a : ℝ) (U P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool)
    (hP : IsProjection P) (hY₀ : IsProjection Y₀)
    (hX : ∀ j, IsProjection (X j)) (hY : ∀ j, IsProjection (Y j)) :
    sigma μ U P Y₀ X Y M positive ≤ baseline J a μ + objective a U P M positive +
      slope M * Real.sqrt (tieError P Y₀ X Y) - μ ^ 2 * tieError P Y₀ X Y := by
  rw [sigma_expand μ U P Y₀ X Y M positive hP hY₀ hX hY]
  have hterm (j : J) : signedEdge P (M j) (endpoint (positive j) (X j) (Y j)) (positive j) ≤
      2 * sign (positive j) * tau (P * M j * P * (M j)ᵀ) +
        2 * ‖M j‖ ^ 2 * Real.sqrt (3 * tieError P Y₀ X Y) := by
    apply signed_edge_upper _ _ _ _ hP
    · cases positive j <;> simp [endpoint, hX, hY]
    · have h := max_le_iff.mp (copy_errors P Y₀ X Y j)
      cases positive j
      · simp only [endpoint, Bool.false_eq_true, ite_false]
        rw [← neg_sub, sq_neg']
        exact h.1
      · simp only [endpoint, ite_true]
        rw [← neg_sub, sq_neg']
        exact h.2
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [Finset.sum_add_distrib] at hsum
  simp_rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hsum
  have he :
      (∑ j, 2 * ‖M j‖ ^ 2 * (Real.sqrt 3 * Real.sqrt (tieError P Y₀ X Y))) =
        slope M * Real.sqrt (tieError P Y₀ X Y) := by
    unfold slope
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hsum
  unfold objective baseline
  linarith

/-- The quantitative signed-edge comparison, optimized over the tie error. -/
theorem sigma_upper (μ a : ℝ) (U P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool) (hμ : 0 < μ)
    (hP : IsProjection P) (hY₀ : IsProjection Y₀)
    (hX : ∀ j, IsProjection (X j)) (hY : ∀ j, IsProjection (Y j)) :
    sigma μ U P Y₀ X Y M positive ≤ baseline J a μ + objective a U P M positive +
      slope M ^ 2 / (4 * μ ^ 2) := by
  refine (sigma_with_error μ a U P Y₀ X Y M positive hP hY₀ hX hY).trans ?_
  have hsq := Real.sq_sqrt (tieError_nonneg P Y₀ X Y)
  have hμ' : 0 < 4 * μ ^ 2 := by positivity
  have h : slope M * Real.sqrt (tieError P Y₀ X Y) - μ ^ 2 * tieError P Y₀ X Y ≤
      slope M ^ 2 / (4 * μ ^ 2) := by
    apply (le_div_iff₀ hμ').2
    nth_rw 2 [← hsq]
    nlinarith [sq_nonneg (2 * μ ^ 2 * Real.sqrt (tieError P Y₀ X Y) - slope M)]
  linarith

/-- A common operator-norm bound gives an error independent of the matrix size. -/
theorem sigma_upper_uniform (μ a B : ℝ) (U P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool) (hμ : 0 < μ)
    (hP : IsProjection P) (hY₀ : IsProjection Y₀)
    (hX : ∀ j, IsProjection (X j)) (hY : ∀ j, IsProjection (Y j))
    (hB : ∀ j, ‖M j‖ ≤ B) :
    sigma μ U P Y₀ X Y M positive ≤ baseline J a μ + objective a U P M positive +
      3 * (Fintype.card J : ℝ) ^ 2 * B ^ 4 / μ ^ 2 := by
  refine (sigma_upper μ a U P Y₀ X Y M positive hμ hP hY₀ hX hY).trans ?_
  apply add_le_add_right
  have hs : (∑ j, ‖M j‖ ^ 2) ≤ (Fintype.card J : ℝ) * B ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        pow_le_pow_left₀ (norm_nonneg (M j)) (hB j) 2)
  have hs' := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sq_nonneg ‖M j‖) hs 2
  calc
    slope M ^ 2 / (4 * μ ^ 2) = 3 * (∑ j, ‖M j‖ ^ 2) ^ 2 / μ ^ 2 := by
      unfold slope
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    _ ≤ 3 * ((Fintype.card J : ℝ) * B ^ 2) ^ 2 / μ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

/-- A uniform objective gap survives the copy construction if the tie strength
makes its error term at most half the gap. -/
theorem sigma_gap (μ a B γ : ℝ) (U P Y₀ : Matrix ι ι ℝ)
    (X Y M : J → Matrix ι ι ℝ) (positive : J → Bool) (hμ : 0 < μ)
    (hP : IsProjection P) (hY₀ : IsProjection Y₀)
    (hX : ∀ j, IsProjection (X j)) (hY : ∀ j, IsProjection (Y j))
    (hB : ∀ j, ‖M j‖ ≤ B) (hJ : objective a U P M positive ≤ -γ)
    (hgap : 3 * (Fintype.card J : ℝ) ^ 2 * B ^ 4 / μ ^ 2 ≤ γ / 2) :
    sigma μ U P Y₀ X Y M positive ≤ baseline J a μ - γ / 2 := by
  linarith [sigma_upper_uniform μ a B U P Y₀ X Y M positive hμ hP hY₀ hX hY hB]

/-- A single positive integer tie strength works for the given number of
couplings, common operator-norm bound, and positive objective gap. -/
theorem exists_tie_strength (J : Type*) [Fintype J] (B γ : ℝ) (hγ : 0 < γ) :
    ∃ μ : ℕ, 0 < μ ∧ 3 * (Fintype.card J : ℝ) ^ 2 * B ^ 4 / (μ : ℝ) ^ 2 ≤ γ / 2 := by
  let numerator := 3 * (Fintype.card J : ℝ) ^ 2 * B ^ 4
  obtain ⟨μ, hμ⟩ := exists_nat_gt (max 1 (2 * numerator / γ))
  have h₁ : 1 < (μ : ℝ) := (le_max_left _ _).trans_lt hμ
  have h₀ : 0 < (μ : ℝ) := by linarith
  refine ⟨μ, by exact_mod_cast h₀, ?_⟩
  have hlarge : 2 * numerator / γ < (μ : ℝ) := (le_max_right _ _).trans_lt hμ
  have hnum := (div_lt_iff₀ hγ).mp hlarge
  have hsq : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by
    nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr h₁.le)]
  have hs := mul_le_mul_of_nonneg_right hsq hγ.le
  apply (div_le_iff₀ (by positivity : 0 < (μ : ℝ) ^ 2)).mpr
  change numerator ≤ γ / 2 * (μ : ℝ) ^ 2
  linarith

end
end Capacity.Ties
