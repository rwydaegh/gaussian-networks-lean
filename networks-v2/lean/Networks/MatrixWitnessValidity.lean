import Networks.MatrixWitnessRankFin
import Networks.MatrixGlobalDomain

/-! Legal domains for the assembled rank coordinates. -/

noncomputable section

namespace Networks.MatrixWitness

open Networks.MatrixLowerClock Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable {Q ι κ : Type}

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)
variable (r : ClockRankPlan d k x a N)
variable (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
variable (L : Fixed.Var Q ι κ → Mat (dimension size Ω))

theorem rankRaw_split_contract (j : Fin d) (t : Fin k) :
    MatrixTransport.opNorm (MatrixRank.splitMatrix (rankRaw hs r hm L) j t) ≤ 1 := by
  rw [rankRaw_splitMatrix]
  change MatrixTransport.opNorm ((splitIso hs r hm j t).submatrix
    (ambientIndex.sumCongr ambientIndex).symm (ambientIndex.sumCongr ambientIndex).symm) ≤ 1
  rw [MatrixRank.opNorm_submatrix_equiv]
  exact contract_of_gram (by rw [splitIso_source, ← twoSupports_mask]) (mask_projection _)

theorem rankRaw_root_contract (j : Fin d) :
    MatrixTransport.opNorm (MatrixRank.rootMatrix (rankRaw hs r hm L) j) ≤ 1 := by
  rw [rankRaw_rootMatrix]
  change MatrixTransport.opNorm ((rootMap (rootSupport hs r j)).submatrix
    ambientIndex.symm (ambientIndex.sumCongr ambientIndex).symm) ≤ 1
  rw [MatrixRank.opNorm_submatrix_equiv]
  exact contract_of_gram (by rw [rootMap_source, ← twoSupports_mask]) (mask_projection _)

theorem rankRaw_valid (pins : MatrixRank.Pins d k ι) (p : Fixed Q ι κ)
    (types : ι → MatrixGlobal.LetterKind) (period : ℕ)
    (hglobal : (MatrixGlobal.system p types period).Valid (spatialRaw hs L)) :
    (MatrixRank.system pins p types period).Valid (rankRaw hs r hm L) := by
  intro v
  cases v with
  | global v => exact hglobal v
  | fraction j t => exact packSquare_projection _ (mask_projection _)
  | reward j => exact packSquare_projection _ (rootReward_projection _)
  | split j t s u =>
    apply (MatrixGlobal.contraction_iff_psd _).mp
    have hc := MatrixRank.blockAt_contraction _ s u (rankRaw_split_contract hs r hm L j t)
    convert hc using 1
    fin_cases s <;> fin_cases u <;> rfl
  | rootMap j s =>
    apply (MatrixGlobal.contraction_iff_psd _).mp
    have hc := MatrixRank.rowBlock_contraction _ s (rankRaw_root_contract hs r hm L j)
    convert hc using 1
    fin_cases s <;> rfl

end Networks.MatrixWitness
