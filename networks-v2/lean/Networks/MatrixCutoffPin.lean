import Networks.MatrixWitnessRankFin
import Networks.MatrixCutoffGlobal
import Networks.MatrixTapePackedBits

/-! The shared bit factor commutes exactly with both finite cutoff branches. -/

noncomputable section

namespace Networks.MatrixCutoffPin

open Matrix MatrixClock MatrixProgram MatrixLowerClock MatrixWitness
open scoped Matrix Kronecker

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable {Q ι κ : Type}

/-- The raw letter behind a pin. The two sign pins use a projection letter. -/
def pinLetter (pins : MatrixRank.Pins d k ι) : MatrixRank.Pin d k → ι
  | .B j t => pins.B j t
  | .C j t => pins.C j t
  | .U => pins.U

private def pinFactor (p : MatrixRank.Pin d k) (B : Matrix Ω Ω ℝ) : Matrix Ω Ω ℝ :=
  match p with
  | .B .. | .C .. => (2 : ℝ) • B - 1
  | .U => B

private def commonPack : Matrix Ω Ω ℝ →ₐ[ℝ] Mat (dimension size Ω) :=
  (packSquare (size := size) (Ω := Ω)).toAlgEquiv.toAlgHom.comp (Tape.tensorRight (Work size) Ω)

private theorem commonPack_transpose (B : Matrix Ω Ω ℝ) :
    (commonPack (size := size) B)ᵀ = commonPack Bᵀ := by
  change (packSquare (Tape.tensorRight (Work size) Ω B))ᵀ =
    packSquare (Tape.tensorRight (Work size) Ω Bᵀ)
  rw [packSquare_transpose, Tape.tensorRight_transpose]

private theorem commonPack_commutes (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (s : Fin 2) (B : Matrix Ω Ω ℝ) :
    commonPack (size := size) B * packSquare (spatialBranch hs s) =
      packSquare (spatialBranch hs s) * commonPack B := by
  change packSquare ((1 : Matrix (Work size) (Work size) ℝ) ⊗ₖ B) * packSquare (spatialBranch hs s) =
    packSquare (spatialBranch hs s) * packSquare (1 ⊗ₖ B)
  rw [← map_mul, ← map_mul, common_commutes_branch hs s B]

private theorem pinValue_packed (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (r : ClockRankPlan d k x a N) (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (L : Fixed.Var Q ι κ → Mat (dimension size Ω)) (pins : MatrixRank.Pins d k ι)
    (pin : MatrixRank.Pin d k) (b : Bool) (B : Matrix Ω Ω ℝ)
    (hB : L (.X (pinLetter pins pin)) = commonPack (size := size) B) :
    MatrixRank.pinValue pins (rankRaw hs r hm L) pin b =
      commonPack (if b then (pinFactor pin B)ᵀ else pinFactor pin B) := by
  have hbase : (MatrixRank.pinExpr pins pin).eval (rankRaw hs r hm L) = commonPack (pinFactor pin B) := by
    cases pin <;>
      simp only [pinLetter] at hB <;>
      simp [MatrixRank.pinExpr, MatrixGlobal.eval_exprSub, Dove.Expr.eval, rankRaw, spatialRaw,
        hB, pinFactor, map_sub, map_smul, map_one]
  cases b <;> simp [MatrixRank.pinValue, hbase, commonPack_transpose]

/-- Each typed pin, in both orientations, commutes with both cutoff branches. -/
theorem pin_cross_of_packed (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (r : ClockRankPlan d k x a N) (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (L : Fixed.Var Q ι κ → Mat (dimension size Ω)) (pins : MatrixRank.Pins d k ι)
    (hpin : ∀ pin, ∃ B : Matrix Ω Ω ℝ,
      L (.X (pinLetter pins pin)) = packSquare ((1 : Matrix (Work size) (Work size) ℝ) ⊗ₖ B)) :
    ∀ pin s b,
      MatrixRank.pinValue pins (rankRaw hs r hm L) pin b * MatrixRank.branchValue (rankRaw hs r hm L) s =
      MatrixRank.branchValue (rankRaw hs r hm L) s * MatrixRank.pinValue pins (rankRaw hs r hm L) pin b := by
  intro pin s b
  obtain ⟨B, hB⟩ := hpin pin
  have hbranch : MatrixRank.branchValue (rankRaw hs r hm L) s = packSquare (spatialBranch hs s) :=
    spatialRaw_branch hs L s
  rw [pinValue_packed hs r hm L pins pin b B hB, hbranch]
  exact commonPack_commutes hs s _

/-- If all levels have the same pin matrix on `Ω`, assembling them gives
exactly the common factor on the full ambient workspace. -/
theorem assemble_pin_packed
    (L : ∀ n : Fin (N + 1), Fixed.Var Q ι κ → Matrix (Fin (size n) × Ω) (Fin (size n) × Ω) ℝ)
    (pins : MatrixRank.Pins d k ι) (B : MatrixRank.Pin d k → Matrix Ω Ω ℝ)
    (hpin : ∀ n pin, L n (.X (pinLetter pins pin)) = Tape.tensorRight (Fin (size n)) Ω (B pin))
    (pin : MatrixRank.Pin d k) :
    MatrixAssembly.assemble packIndex (fun n => L n (.X (pinLetter pins pin))) =
      packSquare ((1 : Matrix (Work size) (Work size) ℝ) ⊗ₖ B pin) := by
  exact MatrixCutoffGlobal.assembled_tensor L _ (B pin) (fun n => hpin n pin)

/-- The ambient pin rows follow directly from the common factors on the local
levels assembled in the finite cutoff basis. -/
theorem pin_cross_of_assembled (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
    (r : ClockRankPlan d k x a N) (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (L : ∀ n : Fin (N + 1), Fixed.Var Q ι κ → Matrix (Fin (size n) × Ω) (Fin (size n) × Ω) ℝ)
    (pins : MatrixRank.Pins d k ι)
    (hpin : ∀ pin, ∃ B : Matrix Ω Ω ℝ,
      ∀ n, L n (.X (pinLetter pins pin)) = Tape.tensorRight (Fin (size n)) Ω B) :
    ∀ pin s b,
      MatrixRank.pinValue pins (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) pin b *
        MatrixRank.branchValue (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) s =
      MatrixRank.branchValue (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) s *
        MatrixRank.pinValue pins (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) pin b := by
  apply pin_cross_of_packed hs r hm _ pins
  intro pin
  obtain ⟨B, hB⟩ := hpin pin
  exact ⟨B, MatrixCutoffGlobal.assembled_tensor L _ B hB⟩

/-- The concrete B, C and U printer symbols satisfy all pin commutation rows
when the tape levels use a common stored chunk. -/
theorem pin_cross_of_symbols {B : ℕ} [NeZero B]
    (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ) (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card (Tape.BitBasis d k B) = r.level n.val)
    (L : ∀ n : Fin (N + 1), Fixed.Var Q (MatrixPrinted.Symbol d k) κ →
      Matrix (Fin (size n) × Tape.BitBasis d k B) (Fin (size n) × Tape.BitBasis d k B) ℝ)
    (chunk : Fin B → Fin d × Fin k → Bool)
    (hB : ∀ n j t, L n (.X (.B j t)) = Tape.tensorRight (Fin (size n)) _ (Tape.bitB chunk j t))
    (hC : ∀ n j t, L n (.X (.C j t)) = Tape.tensorRight (Fin (size n)) _ (Tape.bitC j t))
    (hU : ∀ n, L n (.X .U) = Tape.tensorRight (Fin (size n)) _ (Tape.bitU d k B)) :
    ∀ pin s b,
      MatrixRank.pinValue (MatrixPrinted.Symbol.pins d k) (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) pin b *
        MatrixRank.branchValue (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) s =
      MatrixRank.branchValue (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) s *
        MatrixRank.pinValue (MatrixPrinted.Symbol.pins d k) (rankRaw hs r hm (MatrixCutoffGlobal.assembled L)) pin b := by
  apply pin_cross_of_assembled hs r hm L (MatrixPrinted.Symbol.pins d k)
  intro pin
  cases pin with
  | B j t => exact ⟨Tape.bitB chunk j t, fun n => hB n j t⟩
  | C j t => exact ⟨Tape.bitC j t, fun n => hC n j t⟩
  | U => exact ⟨Tape.bitU d k B, hU⟩

#print axioms pin_cross_of_packed
#print axioms assemble_pin_packed
#print axioms pin_cross_of_symbols

end Networks.MatrixCutoffPin
