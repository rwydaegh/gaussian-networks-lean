import Capacity.Edges
import Mathlib.Basic.Real.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! The exact three-corner lift of an orthogonal word representation. -/

noncomputable section

namespace Networks.Dove

open Matrix
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev LiftMatrix (ι : Type*) := Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ

private abbrev Blocks (ι : Type*) := Matrix (Fin 3) (Fin 3) (Matrix ι ι ℝ)

private def flatten : Blocks ι ≃ₐ[ℝ] LiftMatrix ι :=
  Matrix.compAlgEquiv (Fin 3) ι ℝ ℝ

private theorem flatten_transpose (M : Blocks ι) :
    (flatten M)ᵀ = flatten Mᴴ := by
  apply Matrix.ext
  intro i j
  change M j.1 i.1 j.2 i.2 = (M j.1 i.1)ᴴ i.2 j.2
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply]

private def put (i j : Fin 3) : Matrix ι ι ℝ →ₗ[ℝ] LiftMatrix ι :=
  flatten.toLinearMap.comp (Matrix.singleLinearMap ℝ i j)

private theorem put_apply (i j : Fin 3) (A : Matrix ι ι ℝ) :
    put i j A = flatten (Matrix.single i j A) := rfl

private theorem put_transpose (i j : Fin 3) (A : Matrix ι ι ℝ) :
    (put i j A)ᵀ = put j i Aᵀ := by
  rw [put_apply, flatten_transpose, Matrix.conjTranspose_single, put_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem put_mul (i j k : Fin 3) (A B : Matrix ι ι ℝ) :
    put i j A * put j k B = put i k (A * B) := by
  simp only [put_apply, ← map_mul, Matrix.single_mul_single_same]

private theorem put_mul_of_ne {j k : Fin 3} (h : j ≠ k) (i l : Fin 3)
    (A B : Matrix ι ι ℝ) :
    put i j A * put k l B = 0 := by
  simp only [put_apply, ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ h, map_zero]

private def corner (i : Fin 3) : LiftMatrix ι :=
  put i i (1 : Matrix ι ι ℝ)

private def offDiag (i j : Fin 3) : Matrix ι ι ℝ →ₗ[ℝ] LiftMatrix ι :=
  put i j + (put j i).comp (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap

private theorem offDiag_apply (i j : Fin 3) (A : Matrix ι ι ℝ) :
    offDiag i j A = put i j A + put j i Aᵀ := rfl

private theorem corner_projection (i : Fin 3) : Capacity.Edge.IsProjection (corner i : LiftMatrix ι) :=
  ⟨by simp only [corner, put_transpose, transpose_one],
   by simp only [corner, put_mul, mul_one]⟩

private theorem corner_partition : ∑ i : Fin 3, (corner i : LiftMatrix ι) = 1 := by
  simp only [corner, put_apply, ← map_sum, ← map_one flatten]
  apply congrArg flatten
  rw [Fin.sum_univ_three]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp (config := {decide := true})

private def pair (i j : Fin 3) (A : Matrix ι ι ℝ) (a b c : ℝ) : LiftMatrix ι :=
  a • corner i + c • corner j + b • offDiag i j A

private theorem pair_square (i j : Fin 3) (hij : i ≠ j) (A : Matrix ι ι ℝ)
    (hA : Aᵀ * A = 1 ∧ A * Aᵀ = 1) (a b c : ℝ) :
    pair i j A a b c * pair i j A a b c =
      pair i j A (a * a + b * b) (a * b + b * c) (c * c + b * b) := by
  simp only [pair, corner, offDiag_apply, smul_add, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, put_mul, put_mul_of_ne hij, put_mul_of_ne hij.symm,
    mul_one, one_mul, hA.1, hA.2, smul_zero, zero_add, add_zero]
  module

private theorem pair_projection (i j : Fin 3) (hij : i ≠ j) (A : Matrix ι ι ℝ)
    (hA : Aᵀ * A = 1 ∧ A * Aᵀ = 1) (a b c : ℝ)
    (ha : a * a + b * b = a) (hb : a * b + b * c = b) (hc : c * c + b * b = c) :
    Capacity.Edge.IsProjection (pair i j A a b c) := by
  constructor
  · simp only [pair, corner, offDiag_apply, transpose_add, transpose_smul,
      put_transpose, transpose_one, transpose_transpose]
    rw [add_comm (put j i Aᵀ) (put i j A)]
  · rw [pair_square i j hij A hA, ha, hb, hc]

private theorem pair_support (i j k : Fin 3) (hi : k ≠ i) (hj : k ≠ j)
    (A : Matrix ι ι ℝ) (a b c : ℝ) :
    corner k * pair i j A a b c = 0 := by
  simp only [pair, corner, offDiag_apply, mul_add, Matrix.mul_smul, put_mul_of_ne hi,
    put_mul_of_ne hj, smul_zero, add_zero]

private def triangleColumn (V W : Matrix ι ι ℝ) : Fin 3 → Matrix ι ι ℝ :=
  ![W, V, 1]

private def gram (c : Fin 3 → Matrix ι ι ℝ) : Blocks ι :=
  Matrix.of fun i j => c i * (c j)ᵀ

omit [DecidableEq ι] in
private theorem gram_selfadjoint (c : Fin 3 → Matrix ι ι ℝ) : (gram c)ᴴ = gram c := by
  apply Matrix.ext
  intro i j
  change (c j * (c i)ᵀ)ᴴ = c i * (c j)ᵀ
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

private theorem gram_square (c : Fin 3 → Matrix ι ι ℝ) (d : ℝ)
    (h : ∑ j : Fin 3, (c j)ᵀ * c j = d • 1) :
    gram c * gram c = d • gram c := by
  apply Matrix.ext
  intro i j
  change (∑ k : Fin 3, (c i * (c k)ᵀ) * (c k * (c j)ᵀ)) = d • (c i * (c j)ᵀ)
  calc
    _ = c i * (∑ k : Fin 3, (c k)ᵀ * c k) * (c j)ᵀ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one]

private def triangle (V W : Matrix ι ι ℝ) : LiftMatrix ι :=
  (1 / 3 : ℝ) • flatten (gram (triangleColumn V W))

private theorem triangle_projection (V W : Matrix ι ι ℝ)
    (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1) :
    Capacity.Edge.IsProjection (triangle V W) := by
  have hc : ∑ j : Fin 3, (triangleColumn V W j)ᵀ * triangleColumn V W j =
      (3 : ℝ) • 1 := by
    have h0 : triangleColumn V W 0 = W := rfl
    have h1 : triangleColumn V W 1 = V := rfl
    have h2 : triangleColumn V W 2 = 1 := rfl
    simp only [Fin.sum_univ_three, h0, h1, h2, hV, hW, transpose_one, mul_one]
    module
  constructor
  · simp only [triangle, transpose_smul, flatten_transpose, gram_selfadjoint]
  · simp only [triangle, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
      gram_square _ _ hc, map_smul]
    module

private theorem triangle_row (U V W : Matrix ι ι ℝ)
    (hV : V * Vᵀ = 1) (hW : W * Wᵀ = 1) (h : U * V = W) :
    1 + offDiag 0 1 U + offDiag 1 2 V + offDiag 0 2 W = (3 : ℝ) • triangle V W := by
  have hUV : W * Vᵀ = U := by rw [← h, mul_assoc, hV, mul_one]
  have hVU : V * Wᵀ = Uᵀ := by
    simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hUV
  have hgram : (1 : Blocks ι) + (Matrix.single 0 1 U + Matrix.single 1 0 Uᵀ) +
      (Matrix.single 1 2 V + Matrix.single 2 1 Vᵀ) +
      (Matrix.single 0 2 W + Matrix.single 2 0 Wᵀ) = gram (triangleColumn V W) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [gram, triangleColumn, hUV, hVU, hV, hW]
  rw [triangle, smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul]
  simp only [offDiag_apply, put_apply, ← map_add, ← map_one flatten, hgram]

private def reward (R : Matrix ι ι ℝ) : LiftMatrix ι :=
  (1 / 2 : ℝ) • (put 0 0 R + put 0 1 R + put 1 0 R + put 1 1 R)

private theorem reward_projection (R : Matrix ι ι ℝ) (hR : Capacity.Edge.IsProjection R) :
    Capacity.Edge.IsProjection (reward R) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  constructor
  · simp only [reward, transpose_add, transpose_smul, put_transpose, hR.1]
    abel_nf
  · simp only [reward, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      put_mul, put_mul_of_ne h01, put_mul_of_ne h01.symm, hR.2, zero_add, add_zero]
    module

private theorem reward_below (R U : Matrix ι ι ℝ)
    (hU : U * R = R) (hUt : Uᵀ * R = R) :
    (1 - pair 0 1 U (1 / 2) (1 / 2) (1 / 2)) * reward R = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [sub_mul, one_mul, sub_eq_zero, reward, pair, corner, offDiag_apply,
    Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, put_mul,
    put_mul_of_ne h01, put_mul_of_ne h01.symm, one_mul, hU, hUt, smul_zero, add_zero, zero_add]
  module

private theorem reward_trace (R : Matrix ι ι ℝ) :
    Capacity.Edge.tau (reward R) = Capacity.Edge.tau R / 3 := by
  have htrace : (reward R).trace = R.trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp (config := {decide := true}) [reward, put_apply, flatten, smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [Capacity.Edge.tau, htrace, Capacity.Edge.tau, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, div_div, mul_comm (Fintype.card ι : ℝ)]
  norm_num

/-- All projections and exact rows of the lift. The triangle is used only for the
specified product constraints, and linear rows are passed through the `(0,1)` pair. -/
structure ThreeCornerLift {α : Type*} (U : α → Matrix ι ι ℝ) (one readout : α)
    (R : Matrix ι ι ℝ) where
  e : Fin 3 → LiftMatrix ι
  T : Fin 3 → Fin 3 → α → LiftMatrix ι
  P : Fin 3 → Fin 3 → α → LiftMatrix ι
  W : Fin 3 → Fin 3 → α → LiftMatrix ι
  triangle : α → α → α → LiftMatrix ι
  B : LiftMatrix ι
  e_projection : ∀ i, Capacity.Edge.IsProjection (e i)
  partition : ∑ i, e i = 1
  orthogonal : ∀ i j, i ≠ j → e i * e j = 0
  P_projection : ∀ i j w, i ≠ j → Capacity.Edge.IsProjection (P i j w)
  W_projection : ∀ i j w, i ≠ j → Capacity.Edge.IsProjection (W i j w)
  P_support : ∀ i j k w, k ≠ i → k ≠ j → e k * P i j w = 0
  W_support : ∀ i j k w, k ≠ i → k ≠ j → e k * W i j w = 0
  T_row : ∀ i j w, T i j w = (2 : ℝ) • P i j w - (e i + e j)
  W_row : ∀ i j w, (3 : ℝ) • T i j w + (4 : ℝ) • (e i - e j) =
    (5 : ℝ) • ((2 : ℝ) • W i j w - (e i + e j))
  triangle_projection : ∀ u v w, Capacity.Edge.IsProjection (triangle u v w)
  triangle_row : ∀ u v w, U u * U v = U w →
    1 + T 0 1 u + T 1 2 v + T 0 2 w = (3 : ℝ) • triangle u v w
  linear_row : ∀ (s : Finset α) (a : α → ℝ), (∑ w ∈ s, a w • U w) = 0 →
    ∑ w ∈ s, a w • T 0 1 w = 0
  B_projection : Capacity.Edge.IsProjection B
  B_below_one : (1 - P 0 1 one) * B = 0
  B_below_readout : (1 - P 0 1 readout) * B = 0
  B_trace : Capacity.Edge.tau B = Capacity.Edge.tau R / 3

/-- An orthogonal word representation lifts on three copies of its original space. -/
def threeCornerLift {α : Type*} (U : α → Matrix ι ι ℝ)
    (hU : ∀ w, (U w)ᵀ * U w = 1 ∧ U w * (U w)ᵀ = 1)
    (one readout : α) (hone : U one = 1)
    (R : Matrix ι ι ℝ) (hR : Capacity.Edge.IsProjection R)
    (hreadout : U readout = (2 : ℝ) • R - 1) : ThreeCornerLift U one readout R where
  e := corner
  T i j w := offDiag i j (U w)
  P i j w := pair i j (U w) (1 / 2) (1 / 2) (1 / 2)
  W i j w := pair i j (U w) (9 / 10) (3 / 10) (1 / 10)
  triangle _ v w := triangle (U v) (U w)
  B := reward R
  e_projection := corner_projection
  partition := corner_partition
  orthogonal i j hij := put_mul_of_ne hij i j 1 1
  P_projection i j w hij := pair_projection i j hij (U w) (hU w) _ _ _
    (by norm_num) (by norm_num) (by norm_num)
  W_projection i j w hij := pair_projection i j hij (U w) (hU w) _ _ _
    (by norm_num) (by norm_num) (by norm_num)
  P_support i j k w hi hj := pair_support i j k hi hj (U w) _ _ _
  W_support i j k w hi hj := pair_support i j k hi hj (U w) _ _ _
  T_row i j w := by unfold pair; module
  W_row i j w := by unfold pair; module
  triangle_projection _ v w := triangle_projection (U v) (U w) (hU v).1 (hU w).1
  triangle_row u v w h := triangle_row (U u) (U v) (U w) (hU v).2 (hU w).2 h
  linear_row s a h := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (offDiag 0 1) h
  B_projection := reward_projection R hR
  B_below_one := reward_below R (U one) (by rw [hone, one_mul])
    (by rw [hone, transpose_one, one_mul])
  B_below_readout := by
    have hu : U readout * R = R := by
      rw [hreadout, sub_mul, Matrix.smul_mul, hR.2, one_mul]
      module
    have ht : (U readout)ᵀ = U readout := by
      rw [hreadout, transpose_sub, transpose_smul, hR.1, transpose_one]
    exact reward_below R (U readout) hu (by rw [ht, hu])
  B_trace := reward_trace R

#print axioms threeCornerLift

end Networks.Dove
