import Networks.MatrixWitnessValidity
import Networks.MatrixDimensions
import Networks.MatrixCutoffDefect
import Networks.MatrixCutoffPin

/-! Assemble the exact identities at every rank coordinate of a finite model. -/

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
variable (pins : MatrixRank.Pins d k ι)

theorem rankRaw_exactRows (hk : 0 < k)
    (htarget : ∀ j t, L (.X (pins.T j t)) = packSquare (mask (digitSupport x j t)))
    (hpin : ∀ pin s tr, MatrixRank.pinValue pins (rankRaw hs r hm L) pin tr *
      MatrixRank.branchValue (rankRaw hs r hm L) s =
      MatrixRank.branchValue (rankRaw hs r hm L) s *
        MatrixRank.pinValue pins (rankRaw hs r hm L) pin tr) :
    MatrixRank.ExactRowsExceptRoot pins (rankRaw hs r hm L) where
  fraction_local := rankRaw_fraction_local hs r hm L
  split_local := rankRaw_split_local hs r hm L
  pin_cross := hpin
  split_source := rankRaw_split_source hs r hm L
  split_range := rankRaw_split_range hs r hm L pins htarget
  carry := rankRaw_carry hs r hm L hk
  root_range := rankRaw_root_range hs r hm L

include hm in
/-- One finite vector-rank witness at the requested cutoff. Its active defects
are the missing branch range and the necessary root clipping. -/
theorem rank_finite_model [Fintype Q] [Fintype ι] [Fintype κ]
    (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ) (hk : 0 < k)
    (htarget : ∀ j t, L (.X (pins.T j t)) = packSquare (mask (digitSupport x j t)))
    (hpin : ∀ pin, ∃ B : Matrix Ω Ω ℝ,
      L (.X (MatrixCutoffPin.pinLetter pins pin)) = packSquare (1 ⊗ₖ B))
    (hglobal : (MatrixGlobal.system p types period).Valid (spatialRaw hs L))
    (hrows : ∀ row, ‖(MatrixGlobal.residual p types period row).eval (spatialRaw hs L)‖ ^ 2 ≤ r.h) :
    ∃ X : MatrixRank.Assignment r.ambient d k Q ι κ,
      0 < r.ambient ∧ (MatrixRank.system pins p types period).Valid X ∧
      (MatrixRank.system pins p types period).defect X ≤
        (Fintype.card (MatrixRank.Row d k Q ι κ) : ℝ) * r.h ∧
      ∀ j, (X (.reward j)).trace = (r.root j : ℝ) := by
  let S := MatrixRank.system pins p types period
  have he := rankRaw_exactRows hs r hm L pins hk htarget
    (MatrixCutoffPin.pin_cross_of_packed hs r hm L pins hpin)
  let Model (m : ℕ) : Prop :=
    ∃ X : MatrixRank.Assignment m d k Q ι κ,
      0 < r.ambient ∧ S.Valid X ∧
        S.defect X ≤ (Fintype.card (MatrixRank.Row d k Q ι κ) : ℝ) * r.h ∧
      ∀ j, (X (.reward j)).trace = (r.root j : ℝ)
  have hw : Model (dimension size Ω) :=
    ⟨rankRaw hs r hm L, MatrixSample.ambient_pos r,
      rankRaw_valid hs r hm L pins p types period hglobal,
      rankRaw_defect hs r hm L pins p types period hrows he,
      rankRaw_reward_trace hs r hm L⟩
  exact Eq.mp (congrArg Model (ambient_dimension_eq r hm)) hw

end Networks.MatrixWitness

#print axioms Networks.MatrixWitness.rank_finite_model
