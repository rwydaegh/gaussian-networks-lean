import Networks.MatrixAssemblyGlobal
import Networks.MatrixWitnessFin

/-! The finite workspace satisfies the global polynomial rows up to terminal coverage. -/

namespace Networks.MatrixCutoffGlobal

open Matrix MatrixProgram MatrixAssembly MatrixWitness MatrixLowerClock
open scoped Matrix Matrix.Norms.Frobenius Kronecker
noncomputable section

variable {N d k : ℕ} {x : Fin d → ℕ → Bool} {a : ℕ → ℕ}
variable {size : Fin (N + 1) → ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]
variable {Q ι κ : Type}

variable (L : ∀ n : Fin (N + 1), Fixed.Var Q ι κ →
  Matrix (Fin (size n) × Ω) (Fin (size n) × Ω) ℝ)

/-- Assemble the raw controller variables in the same basis as the finite spatial clock. -/
def assembled (v : Fixed.Var Q ι κ) : Dove.Mat (dimension size Ω) :=
  assemble packIndex (fun n => L n v)

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)

private theorem assignment_eq :
    Global.assignment packIndex (packSquare (mask (fun i => i.1.1 = 0)))
      (packSquare spatialSeed) (fun s => packSquare (spatialUnitary hs s)) L =
    spatialRaw hs (assembled L) := by
  funext v
  cases v <;> rfl

private theorem pack_diagonal (f : Space size Ω → ℝ) :
    packSquare (diagonal f) = diagonal (fun v => f (ambientIndex.symm v)) := by
  change (diagonal f).submatrix ambientIndex.symm ambientIndex.symm = _
  rw [submatrix_diagonal_equiv]
  rfl

theorem assembled_clock :
    MatrixGlobal.clock.eval (spatialRaw hs (assembled L)) =
      assemble packIndex (fun n => MatrixClock.dyadic n.val • 1) := by
  rw [spatialRaw_clock, pack_diagonal, assemble_smul_one]
  rfl

/-- All raw variables have their declared type after assembly and spatial reindexing. -/
theorem assembled_valid (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ)
    (hKind : ∀ n v, Global.KindValid (MatrixGlobal.rawKind types (.local v)) (L n v)) :
    (MatrixGlobal.system p types period).Valid (spatialRaw hs (assembled L)) := by
  rw [← assignment_eq L hs]
  apply Global.valid _ _ _ _ _ types
  · exact packSquare_projection _ (mask_projection _)
  · have h : (1 - (spatialSeed : Matrix (Space size Ω) (Space size Ω) ℝ)ᵀ *
        spatialSeed).PosSemidef := (Dove.isContraction_iff_norm_le_one _).mpr spatialSeed_contract
    have hp : (packSquare (1 - (spatialSeed : Matrix (Space size Ω) (Space size Ω) ℝ)ᵀ *
        spatialSeed)).PosSemidef := h.submatrix ambientIndex.symm
    simpa only [map_sub, map_one, map_mul, packSquare_transpose] using hp
  · intro s
    rw [packSquare_transpose, ← map_mul, spatialUnitary_gram, map_one]
  · exact hKind

/-- Every residual is exact except the coverage defect on the terminal level. -/
theorem row_sqNorm_le (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ)
    (r : ClockRankPlan d k x a N)
    (hm : ∀ n : Fin (N + 1), size n * Fintype.card Ω = r.level n.val)
    (hU : ∀ n, (L n .U)ᵀ * L n .U = 1)
    (hX : ∀ l, types l = .unitary → ∀ n, (L n (.X l))ᵀ * L n (.X l) = 1)
    (hController : ∀ n row, eval
      (Global.localValue L period (fun n => MatrixClock.dyadic n.val) n) (p.residual row) = 0)
    (row : MatrixGlobal.Row Q ι κ) :
    ‖(MatrixGlobal.residual p types period row).eval (spatialRaw hs (assembled L))‖ ^ 2 ≤ r.h := by
  have hh : (0 : ℝ) ≤ r.h := Nat.cast_nonneg _
  have hx := assignment_eq L hs
  have hclock : MatrixGlobal.clock.eval
      (Global.assignment packIndex (packSquare (mask (fun i => i.1.1 = 0)))
        (packSquare spatialSeed) (fun s => packSquare (spatialUnitary hs s)) L) =
      assemble packIndex (fun n => MatrixClock.dyadic n.val • 1) := by
    rw [hx, assembled_clock]
  cases row with
  | coverage => rw [coverage_sqNorm hs (assembled L) p types period r hm]
  | branchUnitary s =>
    simp [spatialRaw_branchUnitary hs (assembled L) p types period s]
  | branchGram s t =>
    simp [spatialRaw_branchGram hs (assembled L) p types period s t]
  | shift s =>
    simp [spatialRaw_shift hs (assembled L) p types period s]
  | locality v =>
    rw [← hx, Global.locality_exact _ _ _ _ _ p types period _ hclock v, norm_zero, zero_pow (by decide)]
    exact hh
  | controllerUnitary =>
    rw [← hx, Global.controllerUnitary_exact _ _ _ _ _ p types period hU, norm_zero, zero_pow (by decide)]
    exact hh
  | letterUnitary l =>
    rw [← hx, Global.letterUnitary_exact _ _ _ _ _ p types period l (hX l),
      norm_zero, zero_pow (by decide)]
    exact hh
  | controller row =>
    rw [← hx, Global.controller_exact _ _ _ _ _ p types period _ hclock row (fun n => hController n row),
      norm_zero, zero_pow (by decide)]
    exact hh

/-- The assembled scalar target is the diagonal mask of the corresponding bit. -/
theorem assembled_target (pins : MatrixRank.Pins d k ι)
    (h : ∀ n j t, L n (.X (pins.T j t)) = if x j (k * n.val + t.val) then 1 else 0)
    (j : Fin d) (t : Fin k) :
    assembled L (.X (pins.T j t)) = packSquare (mask (digitSupport x j t)) := by
  have hscalar : (fun n => L n (.X (pins.T j t))) =
      fun n => (if x j (k * n.val + t.val) then (1 : ℝ) else 0) • 1 := by
    funext n
    rw [h n j t]
    cases x j (k * n.val + t.val) <;> simp
  rw [assembled, hscalar, assemble_smul_one, mask, pack_diagonal]
  rfl

/-- The common bit letter retains its identity workspace factor after assembly. -/
theorem assembled_tensor (l : ι) (B : Matrix Ω Ω ℝ)
    (h : ∀ n, L n (.X l) = (1 : Matrix (Fin (size n)) (Fin (size n)) ℝ) ⊗ₖ B) :
    assembled L (.X l) = packSquare ((1 : Matrix (Work size) (Work size) ℝ) ⊗ₖ B) := by
  rw [assembled, funext h]
  exact reindex_product_one_kronecker (fun n => Fin (size n)) Ω ambientIndex B

#print axioms assembled_valid
#print axioms row_sqNorm_le
#print axioms assembled_target
#print axioms assembled_tensor

end

end Networks.MatrixCutoffGlobal
