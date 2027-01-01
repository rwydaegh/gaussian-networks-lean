import Networks.MatrixBody
import Networks.Gram
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Instances.Real.Lemmas

/-! Block sums of finite matrix assignments and convexity of their simultaneous limits. -/

namespace Networks.MatrixConvex

open Matrix Dove
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius
noncomputable section

section DirectSum

variable {I : Type} [Fintype I] [DecidableEq I] (d : I → ℕ)

private def sumIndex : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) :=
  Fintype.equivFinOfCardEq (by simp)

private def blocks : (∀ i, Mat (d i)) →⋆ₐ[ℝ] Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℝ where
  __ := blockDiagonal'RingHom (fun i => Fin (d i)) ℝ
  commutes' r := by
    change blockDiagonal' (algebraMap ℝ (∀ i, Mat (d i)) r) = _
    simp only [Algebra.algebraMap_eq_smul_one, blockDiagonal'_smul, blockDiagonal'_one]
  map_star' A := blockDiagonal'_conjTranspose A |>.symm

/-- Assemble the indicated family of matrices as a block diagonal matrix on `Fin`. -/
def directSum : (∀ i, Mat (d i)) →⋆ₐ[ℝ] Mat (∑ i, d i) :=
  (Matrix.reindexStarAlgEquiv ℝ ℝ (sumIndex d)).toStarAlgHom.comp (blocks d)

private theorem transpose_directSum (A : ∀ i, Mat (d i)) :
    (directSum d A)ᵀ = directSum d (fun i => (A i)ᵀ) := by
  have h : star A = fun i => (A i)ᵀ := by
    funext i
    rw [Pi.star_apply, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [← h]
  simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (map_star (directSum d) A).symm

theorem trace_directSum (A : ∀ i, Mat (d i)) :
    (directSum d A).trace = ∑ i, (A i).trace := by
  let f (i : Σ i, Fin (d i)) : ℝ := blockDiagonal' A i i
  change (∑ i, f ((sumIndex d).symm i)) = _
  rw [Equiv.sum_comp, Fintype.sum_sigma]
  simp only [f, blockDiagonal'_apply_eq, trace, diag_apply]

theorem frobenius_sq_directSum (A : ∀ i, Mat (d i)) :
    ‖directSum d A‖ ^ 2 = ∑ i, ‖A i‖ ^ 2 := by
  rw [Gram.frobenius_sq_eq_trace, ← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul,
    trace_directSum]
  simp only [Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose,
    Gram.frobenius_sq_eq_trace]

private theorem posSemidef_directSum (A : ∀ i, Mat (d i))
    (hA : ∀ i, (A i).PosSemidef) : (directSum d A).PosSemidef := by
  let B (i : I) := CFC.sqrt (A i)
  have hB : star B * B = A := by
    funext i
    change star (CFC.sqrt (A i)) * CFC.sqrt (A i) = A i
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (A i))).star_eq,
      CFC.sqrt_mul_sqrt_self _ (hA i).nonneg]
  rw [← hB, map_mul, map_star, Matrix.star_eq_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

variable {V J : Type}

/-- Every expression evaluates blockwise, including scalar constants and adjoints. -/
theorem eval_directSum (X : ∀ i, V → Mat (d i)) (p : Expr V) :
    p.eval (fun v => directSum d (fun i => X i v)) =
      directSum d (fun i => p.eval (X i)) := by
  induction p with
  | var v => rfl
  | const q =>
    change (q : ℝ) • 1 = directSum d ((q : ℝ) • 1)
    rw [map_smul, map_one]
  | add p q hp hq =>
    simp only [Expr.eval, hp, hq]
    exact (map_add (directSum d) (fun i => p.eval (X i)) (fun i => q.eval (X i))).symm
  | mul p q hp hq =>
    simp only [Expr.eval, hp, hq]
    exact (map_mul (directSum d) (fun i => p.eval (X i)) (fun i => q.eval (X i))).symm
  | adj p hp =>
    simp only [Expr.eval, hp, transpose_directSum]

/-- Every variable kind in a Dove system is preserved by finite block sums. -/
theorem valid_directSum (k : Kind) (A : ∀ i, Mat (d i))
    (hA : ∀ i, k.Valid (A i)) : k.Valid (directSum d A) := by
  have hsym (h : ∀ i, (A i)ᵀ = A i) : (directSum d A)ᵀ = directSum d A :=
    (transpose_directSum d A).trans (congrArg (directSum d) (funext h))
  have hcontr (h : ∀ i, (1 - (A i)ᵀ * A i).PosSemidef) :
      (1 - (directSum d A)ᵀ * directSum d A).PosSemidef := by
    have H := posSemidef_directSum d (1 - (fun i => (A i)ᵀ) * A) h
    simpa only [map_sub, map_one, map_mul, ← transpose_directSum] using H
  cases k with
  | proj =>
    exact ⟨hsym (fun i => (hA i).1), by
      rw [← map_mul]
      exact congrArg (directSum d) (funext fun i => (hA i).2)⟩
  | contr => exact hcontr hA
  | symm => exact ⟨hsym (fun i => (hA i).1), hcontr (fun i => (hA i).2)⟩

end DirectSum

end

end Networks.MatrixConvex

namespace Networks.MatrixBody.System

open Matrix Dove MatrixConvex
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section

variable {d : ℕ} {V J : Type} [Fintype J] (S : System d V J)

private theorem defect_directSum {I : Type} [Fintype I] [DecidableEq I] (D : I → ℕ)
    (X : ∀ i, V → Mat (D i)) :
    S.defect (fun v => directSum D (fun i => X i v)) = ∑ i, S.defect (X i) := by
  simp only [System.defect, eval_directSum, frobenius_sq_directSum]
  exact Finset.sum_comm

/-- The sums use enough copies of each tuple to put both on the same initial dimension. -/
private theorem approaches_nat_combination {x y : Fin d → ℝ}
    (hx : S.Approaches x) (hy : S.Approaches y) (k l : ℕ) (hkl : 0 < k + l) :
    S.Approaches ((k / ((k : ℝ) + l)) • x + (l / ((k : ℝ) + l)) • y) := by
  intro ε hε
  obtain ⟨n, hn, X, hX, hDX, hrX⟩ := hx ε hε
  obtain ⟨m, hm, Y, hY, hDY, hrY⟩ := hy ε hε
  let I := Fin (k * m) ⊕ Fin (l * n)
  let D : I → ℕ := Sum.elim (fun _ => n) (fun _ => m)
  let A (i : I) : V → Mat (D i) := match i with
    | .inl _ => X
    | .inr _ => Y
  let N := ∑ i, D i
  let Z (v : V) : Mat N := directSum D (fun i => A i v)
  have hN : N = (k + l) * n * m := by
    simp [N, I, D, Fintype.sum_sum_type]
    ring
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  have hNC : (N : ℝ) = ((k : ℝ) + l) * n * m := by exact_mod_cast hN
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hklR : (0 : ℝ) < (k : ℝ) + l := by exact_mod_cast hkl
  have hvalid : S.Valid Z := by
    intro v
    apply valid_directSum
    intro i
    cases i with
    | inl i => exact hX v
    | inr i => exact hY v
  have hdef : S.defect Z = (k : ℝ) * m * S.defect X + (l : ℝ) * n * S.defect Y := by
    rw [show S.defect Z = ∑ i, S.defect (A i) from defect_directSum S D A]
    rw [Fintype.sum_sum_type]
    change (∑ _ : Fin (k * m), S.defect X) + (∑ _ : Fin (l * n), S.defect Y) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have htr (v : V) : (Z v).trace =
      (k : ℝ) * m * (X v).trace + (l : ℝ) * n * (Y v).trace := by
    change (directSum D (fun i => A i v)).trace = _
    rw [trace_directSum, Fintype.sum_sum_type]
    change (∑ _ : Fin (k * m), (X v).trace) + (∑ _ : Fin (l * n), (Y v).trace) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  refine ⟨N, hNpos, Z, hvalid, ?_, ?_⟩
  · rw [hdef, hNC]
    calc
      _ ≤ (k : ℝ) * m * (ε * n) + (l : ℝ) * n * (ε * m) :=
        add_le_add (mul_le_mul_of_nonneg_left hDX (by positivity))
          (mul_le_mul_of_nonneg_left hDY (by positivity))
      _ = _ := by ring
  · intro j
    let a : ℝ := k / ((k : ℝ) + l)
    let b : ℝ := l / ((k : ℝ) + l)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_self hklR.ne']
    have htrace : (Z (S.reward j)).trace / N =
        a * ((X (S.reward j)).trace / n) + b * ((Y (S.reward j)).trace / m) := by
      rw [htr, hNC]
      dsimp [a, b]
      field_simp
    change |(Z (S.reward j)).trace / N - (a * x j + b * y j)| ≤ ε
    rw [htrace, show
      a * ((X (S.reward j)).trace / n) + b * ((Y (S.reward j)).trace / m) -
          (a * x j + b * y j) =
        a * ((X (S.reward j)).trace / n - x j) +
          b * ((Y (S.reward j)).trace / m - y j) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ a * ε + b * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hrX j) ha)
          (mul_le_mul_of_nonneg_left (hrY j) hb)
      _ = ε := by rw [← add_mul, hab, one_mul]

private theorem approaches_rat_combination {x y : Fin d → ℝ}
    (hx : S.Approaches x) (hy : S.Approaches y) (q : ℚ)
    (hq : (q : ℝ) ∈ Set.Icc 0 1) :
    S.Approaches ((q : ℝ) • x + (1 - (q : ℝ)) • y) := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hq' : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 := hq
  rw [Rat.cast_def] at hq'
  have hnR : 0 ≤ (q.num : ℝ) := by
    have h := (le_div_iff₀ hd).1 hq'.1
    rwa [zero_mul] at h
  have hn : 0 ≤ q.num := by exact_mod_cast hnR
  let k := q.num.toNat
  have hk : (k : ℝ) = (q.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hkd : k ≤ q.den := by
    have h : (q.num : ℝ) ≤ q.den := by simpa using (div_le_iff₀ hd).1 hq'.2
    exact_mod_cast hk.trans_le h
  let l := q.den - k
  have hkld : k + l = q.den := by dsimp [l]; omega
  have hkl : 0 < k + l := hkld ▸ q.den_pos
  have hklR : (k : ℝ) + l = q.den := by exact_mod_cast hkld
  have ha : (k : ℝ) / ((k : ℝ) + l) = q := by rw [hklR, hk, Rat.cast_def]
  have hb : (l : ℝ) / ((k : ℝ) + l) = 1 - (q : ℝ) := by
    have h : (k : ℝ) / ((k : ℝ) + l) + (l : ℝ) / ((k : ℝ) + l) = 1 := by
      rw [← add_div, hklR, div_self hd.ne']
    linarith
  rw [← hb, ← ha]
  exact approaches_nat_combination S hx hy k l hkl

/-- Limits in the maximum norm preserve simultaneous realizability. -/
theorem isClosed_approaches : IsClosed {x | S.Approaches x} := by
  apply isClosed_of_closure_subset
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  have hy' : S.Approaches y := hy
  obtain ⟨n, hn, X, hX, hD, hr⟩ := hy' (ε / 2) (by positivity)
  refine ⟨n, hn, X, hX, hD.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    fun j => ?_⟩
  have hj : |y j - x j| ≤ dist x y := by
    rw [dist_comm, dist_eq_norm]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - x) j
  calc
    _ ≤ |(X (S.reward j)).trace / n - y j| + |y j - x j| := by
      rw [show (X (S.reward j)).trace / n - x j =
        ((X (S.reward j)).trace / n - y j) + (y j - x j) by ring]
      exact abs_add_le _ _
    _ ≤ ε := by linarith [hr j, hj]

/-- Every real convex combination is a limit of block sums in rational proportions. -/
theorem convex_approaches : Convex ℝ {x | S.Approaches x} := by
  intro x hx y hy a b ha hb hab
  let f (t : ℝ) : Fin d → ℝ := t • x + (1 - t) • y
  have hf : Continuous f := by fun_prop
  have hc : IsClosed (f ⁻¹' {x | S.Approaches x}) := (S.isClosed_approaches).preimage hf
  let C := Set.Icc (0 : ℝ) 1
  have hC : IsClosed C := isClosed_Icc
  have hCr : closure (C ∩ Set.range (Rat.cast : ℚ → ℝ)) = C := by
    rw [closure_ordConnected_inter_rat (s := C) Set.ordConnected_Icc, hC.closure_eq]
    exact ⟨0, by simp [C], 1, by simp [C], zero_ne_one⟩
  have hs : C ∩ Set.range (Rat.cast : ℚ → ℝ) ⊆ f ⁻¹' {x | S.Approaches x} := by
    rintro _ ⟨hq, q, rfl⟩
    exact approaches_rat_combination S hx hy q hq
  have haC : a ∈ C := ⟨ha, by linarith⟩
  have haC' : a ∈ closure (C ∩ Set.range (Rat.cast : ℚ → ℝ)) := by rwa [hCr]
  have hm : a ∈ f ⁻¹' {x | S.Approaches x} := (hc.closure_subset_iff.mpr hs) haC'
  change S.Approaches (a • x + b • y)
  have h : b = 1 - a := by linarith
  rw [h]
  exact hm

/-- If every point of a set is approached, so is every point of its closed convex hull. -/
theorem approaches_closure_convexHull {points : Set (Fin d → ℝ)}
    (h : ∀ x ∈ points, S.Approaches x) :
    ∀ x ∈ closure (convexHull ℝ points), S.Approaches x :=
  (S.isClosed_approaches.closure_subset_iff).mpr (convexHull_min h S.convex_approaches)

#print axioms approaches_closure_convexHull

end

end Networks.MatrixBody.System
