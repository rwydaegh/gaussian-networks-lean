import Networks.MatrixWitnessValidity

/-! Count the Frobenius cost of the clipped root map in the finite cutoff witness. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable {Q ι κ : Type}

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
variable (r : ClockRankPlan d k x a N)
variable (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
variable (L : Fixed.Var Q ι κ → Mat (dimension size Ω))

private theorem root_compression (j : Fin d) :
    rankRaw hs r hm L (.global .root) * rankRaw hs r hm L (.fraction j 0) *
      rankRaw hs r hm L (.global .root) = packSquare (mask (rootSupport (Ω := Ω) hs r j)) := by
  change packSquare (mask (fun i : Space size Ω => i.1.1 = 0)) *
      packSquare (mask (fractionSupport hs r j 0)) *
      packSquare (mask (fun i : Space size Ω => i.1.1 = 0)) = _
  rw [← map_mul, ← map_mul]
  apply congrArg packSquare
  simp only [mask, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i.1.1 = 0 <;> by_cases hj : fractionSupport hs r j 0 i <;>
    simp [rootSupport, atLevel, hi, hj]

private theorem root_gram (j : Fin d) :
    (MatrixRank.rootMatrix (rankRaw hs r hm L) j)ᴴ * MatrixRank.rootMatrix (rankRaw hs r hm L) j =
      fromBlocks (packSquare (mask (rootSupport (Ω := Ω) hs r j))) 0 0
        (packSquare (mask (prefixSupport (rootSupport (Ω := Ω) hs r j)
          (rootClip (rootSupport (Ω := Ω) hs r j))))) := by
  rw [rankRaw_rootMatrix, conjTranspose_eq_transpose_of_trivial, rect_reindex_transpose,
    rect_reindex_mul, rootMap_source, rect_reindex_blocks]
  rfl

variable (pins : MatrixRank.Pins d k ι) (p : Fixed Q ι κ)
variable (types : ι → MatrixGlobal.LetterKind) (period : ℕ)

/-- The second diagonal block is the only root source row that can be lost. -/
theorem rankRaw_rootSource_residual (j : Fin d) (s t : Fin 2) :
    (MatrixRank.residual pins p types period (.rootSource j s t)).eval (rankRaw hs r hm L) =
      if s = 1 ∧ t = 1 then
        packSquare (mask (prefixSupport (rootSupport (Ω := Ω) hs r j) (rootClip (rootSupport (Ω := Ω) hs r j))) -
          mask (rootSupport (Ω := Ω) hs r j))
      else 0 := by
  rw [MatrixRank.eval_root_source, root_compression, root_gram]
  fin_cases s <;> fin_cases t <;> ext i l <;>
    simp [MatrixRank.blockAt, MatrixRank.blockIndex, map_sub]

/-- The squared norm of the only possible root source residual equals its
missing integer dimension. -/
theorem rankRaw_rootSource_sqNorm (j : Fin d) (s t : Fin 2) :
    ‖(MatrixRank.residual pins p types period (.rootSource j s t)).eval (rankRaw hs r hm L)‖ ^ 2 =
      if s = 1 ∧ t = 1 then (2 * r.rank 0 j 0 - r.root j : ℕ) else 0 := by
  rw [rankRaw_rootSource_residual]
  split_ifs with h
  · have hc : Fintype.card {i // rootSupport (Ω := Ω) hs r j i} = r.rank 0 j 0 :=
      fractionSupport_card hs r hm 0 j 0
    rw [packSquare_sqNorm, rootMap_missing, hc]
    change ((2 * r.rank 0 j 0 - min (2 * r.rank 0 j 0) (dimension size Ω) : ℕ) : ℝ) = _
    rw [ambient_dimension_eq r hm, r.root_eq]
  · simp

/-- Each rank row pays at most the cutoff multiplicity in squared Frobenius norm. -/
theorem rankRaw_row_sqNorm_le
    (hglobal : ∀ z, ‖(MatrixGlobal.residual p types period z).eval (spatialRaw hs L)‖ ^ 2 ≤ r.h)
    (hexact : MatrixRank.ExactRowsExceptRoot pins (rankRaw hs r hm L))
    (z : MatrixRank.Row d k Q ι κ) :
    ‖(MatrixRank.residual pins p types period z).eval (rankRaw hs r hm L)‖ ^ 2 ≤ r.h := by
  have hnonneg : (0 : ℝ) ≤ r.h := by positivity
  cases z with
  | global z =>
    rw [MatrixRank.eval_global]
    exact hglobal z
  | rootSource j s t =>
    rw [rankRaw_rootSource_sqNorm]
    split_ifs
    · exact_mod_cast r.root_loss j
    · exact hnonneg
  | fractionLocal j u => simp [hexact.fraction_local, hnonneg]
  | splitLocal j u s t => simp [hexact.split_local, hnonneg]
  | pinCross pin s t => simp [hexact.pin_cross, hnonneg]
  | splitSource j u s t =>
    rw [MatrixRank.eval_split_source, hexact.split_source, sub_self]
    change ‖(0 : Mat (dimension size Ω))‖ ^ 2 ≤ _
    simp [hnonneg]
  | splitRange j u s t =>
    rw [MatrixRank.eval_split_range, hexact.split_range, sub_self]
    change ‖(0 : Mat (dimension size Ω))‖ ^ 2 ≤ _
    simp [hnonneg]
  | carry j => simp [hexact.carry, hnonneg]
  | rootRange j =>
    rw [MatrixRank.eval_root_range, hexact.root_range, sub_self]
    simp [hnonneg]

/-- The finite witness has ambient squared defect at most the number of
polynomial rows times the last level's multiplicity. -/
theorem rankRaw_defect [Fintype Q] [Fintype ι] [Fintype κ]
    (hglobal : ∀ z, ‖(MatrixGlobal.residual p types period z).eval (spatialRaw hs L)‖ ^ 2 ≤ r.h)
    (hexact : MatrixRank.ExactRowsExceptRoot pins (rankRaw hs r hm L)) :
    (MatrixRank.system pins p types period).defect (rankRaw hs r hm L) ≤
      (Fintype.card (MatrixRank.Row d k Q ι κ) : ℝ) * r.h := by
  calc
    _ = ∑ z : MatrixRank.Row d k Q ι κ,
        ‖(MatrixRank.residual pins p types period z).eval (rankRaw hs r hm L)‖ ^ 2 := rfl
    _ ≤ ∑ _z : MatrixRank.Row d k Q ι κ, (r.h : ℝ) :=
      Finset.sum_le_sum fun z _ => rankRaw_row_sqNorm_le hs r hm L pins p types period hglobal hexact z
    _ = _ := by simp [nsmul_eq_mul]

#print axioms rankRaw_defect

end Networks.MatrixWitness
