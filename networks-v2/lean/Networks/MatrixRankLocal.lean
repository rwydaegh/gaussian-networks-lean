import Networks.MatrixRankDigit
import Networks.MatrixGlobalClock
import Networks.MatrixRound

/-! Project the ambient rank registers to their rounded dyadic levels. -/

noncomputable section

namespace Networks.MatrixRank

open Matrix Capacity.Edge Networks.MatrixClock Networks.MatrixProgram
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q ι κ : Type}

abbrev globalAssignment (x : Assignment N d k Q ι κ) : MatrixGlobal.Assignment N Q ι κ := x ∘ Var.global

def error [Fintype Q] [Fintype ι] [Fintype κ] (pins : Pins d k ι) (p : Fixed Q ι κ)
    (types : ι → MatrixGlobal.LetterKind) (period : ℕ) (x : Assignment N d k Q ι κ) : ℝ :=
  Real.sqrt ((system pins p types period).defect x)

def localityBudget (δ : ℝ) (l : ℕ) : ℝ := 32 * (2 : ℝ) ^ (l + 1) * δ

theorem valid_global (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
    (period : ℕ) (x : Assignment N d k Q ι κ) (hx : (system pins p types period).Valid x) :
    (MatrixGlobal.system p types period).Valid (globalAssignment x) := fun v => hx (.global v)

theorem global_error_le [Fintype Q] [Fintype ι] [Fintype κ] (pins : Pins d k ι)
    (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind) (period : ℕ) (x : Assignment N d k Q ι κ) :
    MatrixGlobal.error p types period (globalAssignment x) ≤ error pins p types period x := by
  classical
  apply Real.sqrt_le_sqrt
  let e : MatrixGlobal.Row Q ι κ ↪ Row d k Q ι κ := ⟨Row.global, fun _ _ h => Row.global.inj h⟩
  let f := fun r => ‖(residual pins p types period r).eval x‖ ^ 2
  calc
    (MatrixGlobal.system p types period).defect (globalAssignment x) =
      ∑ r ∈ Finset.univ.map e, f r := by
        rw [Dove.System.defect, Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        change ‖(MatrixGlobal.residual p types period r).eval (globalAssignment x)‖ ^ 2 =
          ‖(residual pins p types period (.global r)).eval x‖ ^ 2
        rw [eval_global]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The selected local digit projections, shared with the printed equations. -/
structure DigitRegisters (pins : Pins d k ι) (x : Assignment N d k Q ι κ)
    (E : ℕ → Mat N) (δ : ℝ) where
  T : ℕ → Fin d → Fin k → Mat N
  projection : ∀ l j r, IsProjection (T l j r)
  close : ∀ l j r, ‖E l * targetValue pins x j r * E l - T l j r‖ ≤ localityBudget δ l

/-- The fractional registers supported on the rounded levels. -/
structure LocalRegisters (pins : Pins d k ι) (x : Assignment N d k Q ι κ)
    (E : ℕ → Mat N) (δ : ℝ) (D : DigitRegisters pins x E δ) where
  F : ℕ → Fin d → Fin (k + 1) → Mat N
  projection : ∀ l j r, IsProjection (F l j r)
  supported : ∀ l j r, E l * F l j r = F l j r
  close : ∀ l j r, ‖E l * x (.fraction j r) * E l - F l j r‖ ≤ localityBudget δ l
  split_grams : ∀ l j r,
    let A := squareMap (fun s t => E l * x (.split j r s t) * E l)
    ‖Aᴴ * A - fromBlocks (F l j r.castSucc) 0 0 (F l j r.castSucc)‖ ≤ 8 * localityBudget δ l ∧
      ‖A * Aᴴ - fromBlocks (D.T l j r) 0 0 (F l j r.succ)‖ ≤ 8 * localityBudget δ l
  root_rank : ∀ j, |(x (.reward j)).trace - 2 * (F 0 j 0).trace| ≤ 64 * localityBudget δ 0 ^ 2

set_option maxHeartbeats 1300000 in
/-- A single ambient defect controls all the local rank split rows and the root readout. -/
theorem exists_local_registers [Fintype Q] [Fintype ι] [Fintype κ]
    (pins : Pins d k ι) (p : Fixed Q ι κ) (types : ι → MatrixGlobal.LetterKind)
    (period : ℕ) (x : Assignment N d k Q ι κ) (hx : (system pins p types period).Valid x)
    (C : MatrixGlobal.RoundedClock (globalAssignment x)
      (MatrixGlobal.error p types period (globalAssignment x)))
    (D : DigitRegisters pins x C.levels.E (error pins p types period x)) :
    Nonempty (LocalRegisters pins x C.levels.E (error pins p types period x) D) := by
  let δ := error pins p types period x
  let E := C.levels.E
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hrow r : ‖(residual pins p types period r).eval x‖ ≤ δ := row_le_error pins p types period x r
  have hround : ‖clockValue x - C.levels.B‖ ≤ 6 * δ := C.round_error.trans
    (mul_le_mul_of_nonneg_left (global_error_le pins p types period x) (by norm_num))
  have hloc₀ (l : ℕ) (X : Mat N) (hX : Contraction X)
      (hraw : ‖clockValue x * X - X * clockValue x‖ ≤ δ) :
      ‖E l * X - X * E l‖ ≤ localityBudget δ l := by
    have hb := C.levels.letter X hX l
    have hb' : ‖E l * X - X * E l‖ ≤ (2 : ℝ) ^ (l + 1) * (δ + 2 * (6 * δ)) := by
      refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
      · simpa only [clockValue, MatrixGlobal.eval_clock] using hraw
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [clockValue, MatrixGlobal.eval_clock] using hround
    unfold localityBudget
    nlinarith only [hb', mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (l + 1)) hδ]
  have hcompress (l : ℕ) (X : Mat N) (hX : IsProjection X)
      (hraw : ‖clockValue x * X - X * clockValue x‖ ≤ δ) :
      ∃ G, IsProjection G ∧ E l * G = G ∧ ‖E l * X * E l - G‖ ≤ localityBudget δ l := by
    obtain ⟨G, hG, hEG, -, -, hdist⟩ := MatrixRound.exists_compression_projection_sq (E l) X
      (C.levels.projection l) hX
    refine ⟨G, hG, hEG, ?_⟩
    have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hdist
    exact hp.trans (((projection_letter_leakage (C.levels.projection l) X).1).trans
      (hloc₀ l X (contraction_projection hX) hraw))
  have hf l (j : Fin d) (r : Fin (k + 1)) := hcompress l (x (.fraction j r)) (hx (.fraction j r))
    (by simpa only [eval_fraction_local] using hrow (.fractionLocal j r))
  choose F hFp hFs hFc using hf
  have hnonneg l : 0 ≤ localityBudget δ l := by unfold localityBudget; positivity
  have hδl l : δ ≤ localityBudget δ l := by
    have hh : (1 : ℝ) ≤ (2 : ℝ) ^ (l + 1) := one_le_pow₀ (by norm_num)
    have hh' : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ (l + 1) := by linarith
    simpa [localityBudget] using mul_le_mul_of_nonneg_right hh' hδ
  refine ⟨⟨F, hFp, hFs, hFc, ?_, ?_⟩⟩
  · intro l j r
    let A := fun s t => x (.split j r s t)
    have hA s t : Contraction (A s t) := MatrixGlobal.kind_contraction (hx (.split j r s t))
    exact compressed_split_grams (E l) A (x (.fraction j r.castSucc)) (x (.fraction j r.succ))
      (targetValue pins x j r) (F l j r.castSucc) (F l j r.succ) (D.T l j r)
      (C.levels.projection l) hA (hnonneg l)
      (fun s t => hloc₀ l _ (hA s t) (by simpa only [eval_split_local] using hrow (.splitLocal j r s t)))
      (fun s t => by simpa only [eval_split_source, splitMatrix, squareMap, A] using
        (hrow (.splitSource j r s t)).trans (hδl l))
      (fun s t => by simpa only [eval_split_range, splitMatrix, squareMap, A] using
        (hrow (.splitRange j r s t)).trans (hδl l))
      (hFc l j r.castSucc) (hFc l j r.succ) (D.close l j r)
  · intro j
    have hE : E 0 = x (.global .root) := C.levels.root
    exact root_rank_of_rows (rootMatrix x j) (x (.global .root) * x (.fraction j 0) * x (.global .root))
      (F 0 j 0) (x (.reward j)) (hFp 0 j 0) (hx (.reward j)) (hnonneg 0)
      (fun s t => by simpa only [eval_root_source] using (hrow (.rootSource j s t)).trans (hδl 0))
      (by simpa only [eval_root_range] using (hrow (.rootRange j)).trans (hδl 0))
      (by simpa only [hE] using hFc 0 j 0)

end Networks.MatrixRank
