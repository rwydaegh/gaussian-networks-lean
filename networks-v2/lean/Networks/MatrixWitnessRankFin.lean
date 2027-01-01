import Networks.MatrixWitnessFin
import Networks.MatrixRankSubmatrix

/-! The finite rank assignment in the ambient polynomial syntax. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix Matrix.Norms.Frobenius Kronecker

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable {Q ι κ : Type}

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
variable (r : ClockRankPlan d k x a N)
variable (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
variable (L : Fixed.Var Q ι κ → Mat (dimension size Ω))

def copyIndex {α : Type*} (s : Fin 2) (i : α) : α ⊕ α :=
  if s = 0 then Sum.inl i else Sum.inr i

@[simp] theorem copyIndex_left {α : Type*} (i : α) : copyIndex 0 i = Sum.inl i := rfl
@[simp] theorem copyIndex_right {α : Type*} (i : α) : copyIndex 1 i = Sum.inr i := rfl

def rootSupport (j : Fin d) (i : Space size Ω) : Prop :=
  atLevel 0 i ∧ fractionSupport hs r j 0 i

instance rootSupportDecidable (j : Fin d) : DecidablePred (rootSupport (Ω := Ω) hs r j) :=
  fun i => inferInstanceAs (Decidable (atLevel 0 i ∧ fractionSupport hs r j 0 i))

def rankRaw :
    MatrixRank.Assignment (dimension size Ω) d k Q ι κ
  | .global v => spatialRaw hs L v
  | .fraction j t => packSquare (mask (fractionSupport hs r j t))
  | .split j t s u => packSquare ((splitIso hs r hm j t).submatrix (copyIndex s) (copyIndex u))
  | .rootMap j s => packSquare ((rootMap (rootSupport hs r j)).submatrix id (copyIndex s))
  | .reward j => packSquare (rootReward (rootSupport hs r j))

theorem rankRaw_splitMatrix (j : Fin d) (t : Fin k) :
    MatrixRank.splitMatrix (rankRaw hs r hm L) j t =
      Matrix.reindex (ambientIndex.sumCongr ambientIndex) (ambientIndex.sumCongr ambientIndex)
        (splitIso (Ω := Ω) hs r hm j t) := by
  ext i l
  cases i <;> cases l <;> rfl

theorem rankRaw_rootMatrix (j : Fin d) :
    MatrixRank.rootMatrix (rankRaw hs r hm L) j =
      Matrix.reindex ambientIndex (ambientIndex.sumCongr ambientIndex) (rootMap (rootSupport (Ω := Ω) hs r j)) := by
  ext i l
  cases l <;> rfl

theorem rankRaw_split_source (j : Fin d) (t : Fin k) :
    (MatrixRank.splitMatrix (rankRaw hs r hm L) j t)ᴴ * MatrixRank.splitMatrix (rankRaw hs r hm L) j t =
      fromBlocks ((rankRaw hs r hm L) (.fraction j t.castSucc)) 0 0
        ((rankRaw hs r hm L) (.fraction j t.castSucc)) := by
  rw [rankRaw_splitMatrix, conjTranspose_eq_transpose_of_trivial, rect_reindex_transpose,
    rect_reindex_mul, splitIso_source, rect_reindex_blocks]
  simp [rankRaw, packSquare]

theorem rankRaw_split_range (pins : MatrixRank.Pins d k ι)
    (htarget : ∀ j t, L (.X (pins.T j t)) = packSquare (mask (digitSupport x j t)))
    (j : Fin d) (t : Fin k) :
    MatrixRank.splitMatrix (rankRaw hs r hm L) j t * (MatrixRank.splitMatrix (rankRaw hs r hm L) j t)ᴴ =
      fromBlocks (MatrixRank.targetValue pins (rankRaw hs r hm L) j t) 0 0
        ((rankRaw hs r hm L) (.fraction j t.succ)) := by
  rw [rankRaw_splitMatrix, conjTranspose_eq_transpose_of_trivial, rect_reindex_transpose,
    rect_reindex_mul, splitIso_range, rect_reindex_blocks]
  simp [MatrixRank.targetValue, rankRaw,
    spatialRaw, htarget, packSquare]

theorem rankRaw_root_range (j : Fin d) :
    MatrixRank.rootMatrix (rankRaw hs r hm L) j * (MatrixRank.rootMatrix (rankRaw hs r hm L) j)ᴴ =
      (rankRaw hs r hm L) (.reward j) := by
  rw [rankRaw_rootMatrix, conjTranspose_eq_transpose_of_trivial, rect_reindex_transpose,
    rect_reindex_mul, rootMap_range]
  rfl

theorem rankRaw_reward_trace (j : Fin d) :
    ((rankRaw hs r hm L) (.reward j)).trace = r.root j := by
  have hp : Fintype.card {i // rootSupport (Ω := Ω) hs r j i} = r.rank 0 j 0 :=
    fractionSupport_card hs r hm 0 j 0
  rw [rankRaw, packSquare_trace, rootReward_trace, hp]
  change ((min (2 * r.rank 0 j 0) (dimension size Ω) : ℕ) : ℝ) = r.root j
  rw [ambient_dimension_eq r hm, r.root_eq]

theorem rankRaw_fraction_local (j : Fin d) (t : Fin (k + 1)) :
    MatrixRank.clockValue (rankRaw hs r hm L) * (rankRaw hs r hm L) (.fraction j t) =
      (rankRaw hs r hm L) (.fraction j t) * MatrixRank.clockValue (rankRaw hs r hm L) := by
  change MatrixGlobal.clock.eval (spatialRaw hs L) * packSquare (mask (fractionSupport hs r j t)) =
      packSquare (mask (fractionSupport hs r j t)) * MatrixGlobal.clock.eval (spatialRaw hs L)
  rw [spatialRaw_clock, ← map_mul, ← map_mul]
  congr 1
  simp only [mask, diagonal_mul_diagonal, mul_comm]

theorem rankRaw_split_local (j : Fin d) (t : Fin k) (s u : Fin 2) :
    MatrixRank.clockValue (rankRaw hs r hm L) * (rankRaw hs r hm L) (.split j t s u) =
      (rankRaw hs r hm L) (.split j t s u) * MatrixRank.clockValue (rankRaw hs r hm L) := by
  let A := (splitIso (Ω := Ω) hs r hm j t).submatrix (copyIndex s) (copyIndex u)
  change MatrixGlobal.clock.eval (spatialRaw hs L) * packSquare A =
    packSquare A * MatrixGlobal.clock.eval (spatialRaw hs L)
  rw [spatialRaw_clock, ← map_mul, ← map_mul]
  congr 1
  ext i l
  rw [diagonal_mul, mul_diagonal]
  by_cases h : i.1.1 = l.1.1
  · have hh : spectralLabel i = spectralLabel l := congrArg (fun n : Fin (N + 1) => dyadic n.val) h
    rw [hh, mul_comm]
  · have hh : doubleLevel (copyIndex s i) ≠ doubleLevel (copyIndex u l) := by
      fin_cases s <;> fin_cases u <;> exact h
    have hz : A i l = 0 := splitIso_entry_level hs r hm j t hh
    simp [hz]

theorem rankRaw_carry (hk : 0 < k) (j : Fin d) :
    (rankRaw hs r hm L) (.fraction j (Fin.last k)) =
      MatrixRank.ambientClockRow (rankRaw hs r hm L) *
        fromBlocks ((rankRaw hs r hm L) (.fraction j 0)) 0 0 ((rankRaw hs r hm L) (.fraction j 0)) *
        (MatrixRank.ambientClockRow (rankRaw hs r hm L))ᴴ := by
  have hb (s : Fin 2) : MatrixRank.branchValue (rankRaw hs r hm L) s = packSquare (spatialBranch hs s) :=
    spatialRaw_branch hs L s
  have hzero : (rankRaw hs r hm L) (.fraction j 0) = packSquare (mask (fractionBase r j 0)) := by
    change packSquare (mask (fractionSupport hs r j 0)) = _
    apply congrArg packSquare
    apply mask_congr
    intro i
    rw [fractionSupport_root hs r hk]
  have hlast : (rankRaw hs r hm L) (.fraction j (Fin.last k)) =
      packSquare (mask (carrySupport hs (fractionBase r j 0))) := by
    change packSquare (mask (fractionSupport hs r j (Fin.last k))) = _
    apply congrArg packSquare
    exact mask_congr (fun i => by simp [fractionSupport])
  simp only [MatrixRank.ambientClockRow, conjTranspose_eq_transpose_of_trivial, fromCols_mul_fromBlocks,
    transpose_fromCols, fromCols_mul_fromRows, mul_zero, add_zero, zero_add, hb, hzero, hlast,
    packSquare_transpose, ← map_mul, ← map_add]
  exact congrArg packSquare (spatialCarry hs (fractionBase r j 0)).symm

end Networks.MatrixWitness
