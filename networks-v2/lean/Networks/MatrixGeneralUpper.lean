import Networks.MatrixStable
import Networks.MatrixRankLevels
import Networks.MatrixGeneralBound

/-! Simultaneous extraction of the data in the upper half of the clock lemma. -/

noncomputable section

namespace Networks.MatrixSample

open Matrix MatrixProgram MatrixPrinted MatrixClock MatrixBound
open scoped Matrix Matrix.Norms.Frobenius

variable {N d k : ℕ} {Q κ : Type}

/-- The absolute exponential base for all local errors. The Frobenius norm is
unnormalized here. Dividing by the square root of the ambient dimension gives
exactly the convention in the clock lemma. -/
def upperError (C δ : ℝ) (n : ℕ) : ℝ := C * (512 : ℝ) ^ (n + 1) * δ

/-- The levels, rank projections and rectangular maps use the same ambient
assignment, spectral levels and controller coordinates. -/
structure ClockExtraction (s : Seeds d k) (rewards : Fin d → Mat N) (δ C : ℝ) where
  E : ℕ → Mat N
  projection : ∀ n, Capacity.Edge.IsProjection (E n)
  orthogonal : ∀ n m, n ≠ m → E n * E m = 0
  c : ∀ n, GraphCorner.Coordinates (E n)
  A : ∀ n, Symbol d k → Mat (c n).dim
  typed : ∀ n i, (Symbol.types i).localKind.Valid (A n i)
  tests : ∀ n, LevelTests (s n) (A n) (upperError C δ n)
  orientation : ∀ n, ‖A n .Ua - (A n .U)ᵀ‖ ≤ upperError C δ n ∧
    ‖A n .Ja - (A n .J)ᵀ‖ ≤ upperError C δ n
  emitted : ∀ n row, row ∈ MatrixRender.rows (s n) →
    ‖MatrixPrintWords.eval (A n) row‖ ≤ upperError C δ n
  M : ∀ n, Matrix (Fin (c n).dim) (Fin (c (n + 1)).dim ⊕ Fin (c (n + 1)).dim) ℝ
  opNorm : ∀ n, MatrixTransport.opNorm (M n) ≤ Real.sqrt 2
  source : ∀ n, ‖(M n)ᴴ * M n - 1‖ ≤ upperError C δ n
  target : ∀ n, ‖M n * (M n)ᴴ - 1‖ ≤ upperError C δ n
  transport : ∀ n (i : Fin (d * (k * (n + 1)))),
    let X := bits (n + 1) (A n) i
    let X' := bits (n + 2) (A (n + 1)) (MatrixWord.prefixIndex d k (n + 1) i)
    ‖X * M n - M n * fromBlocks X' 0 0 X'‖ ≤ upperError C δ n
  F : ℕ → Fin d → Mat N
  fraction_projection : ∀ n j, Capacity.Edge.IsProjection (F n j)
  fraction_supported : ∀ n j, E n * F n j = F n j
  root_mass : |2 * (E 0).trace - N| ≤ 262144 * δ ^ 2
  root_reward : ∀ j, |(rewards j).trace - 2 * (F 0 j).trace| ≤ 262144 * δ ^ 2
  rank : ∀ n j,
    |(2 : ℝ) ^ k * (F n j).trace -
      (∑ r : Fin k, (2 : ℝ) ^ (k - 1 - r.val) * (A n (.T j r)).trace) -
      2 * (F (n + 1) j).trace| ≤ (upperError C δ n) ^ 2

/-- The upper clock assertion for a fixed seed printer. `C` is chosen before
any ambient dimension or assignment. -/
def ClockUpper [Fintype Q] [Fintype κ] (p : Fixed Q (Symbol d k) κ) (L : ℕ)
    (s : Seeds d k) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C), ∀ (N : ℕ) (x : Point N d k Q κ), (ambient p L).Valid x →
    Nonempty (ClockExtraction s (fun j => x (.reward j)) (delta p L x) C)

private theorem levelTests_weaken {n m : ℕ} {s : MatrixSeed.ListOfRows (d * (k * (n + 1)))}
    {A : Symbol d k → Mat m} {a b : ℝ} (h : LevelTests s A a) (hab : a ≤ b) : LevelTests s A b where
  tests := {
    nonneg := h.tests.nonneg.trans hab
    claim := h.tests.claim
    data := h.tests.data
    shift := h.tests.shift
    contract := h.tests.contract
    symm := fun i => (h.tests.symm i).trans hab
    idem := fun i => (h.tests.idem i).trans hab
    comm := fun i j => (h.tests.comm i j).trans hab
    commE := fun i => (h.tests.commE i).trans hab
    commD := fun i => (h.tests.commD i).trans hab
    commJ := fun i => (h.tests.commJ i).trans hab
    cover := h.tests.cover.trans hab
    decodeE := fun i => (h.tests.decodeE i).trans hab
    rows := fun r => (h.tests.rows r).trans hab
    pins := fun i => (h.tests.pins i).trans hab }
  digit := fun j r => (h.digit j r).trans hab
  digit_proj := h.digit_proj

private theorem adjoint_error {m : ℕ} {U V : Mat m} (hU : Contraction U) (hu : Uᵀ * U = 1) :
    ‖V - Uᵀ‖ ≤ ‖U * V - 1‖ := by
  have he : Uᵀ * (U * V - 1) = V - Uᵀ := by rw [mul_sub, ← mul_assoc, hu, one_mul, mul_one]
  rw [← he]
  exact mul_left_le hU.transpose _

private structure UpperBudget {d k : ℕ} (s : Seeds d k) (v C : ℝ) : Prop where
  tests : ∀ n δ, 0 ≤ δ → (renderFactor s n * v) * 256 ^ n * δ ≤ upperError C δ n
  emitted : ∀ n δ, 0 ≤ δ → v * 256 ^ n * δ ≤ upperError C δ n
  grams : ∀ n δ, 0 ≤ δ → levelGramBudget (6 * δ) n ≤ upperError C δ n
  transport : ∀ (n : ℕ) δ, 0 ≤ δ →
    (4 * (n : ℝ) + 4) * MatrixCross.pinTransportBudget δ n ≤ upperError C δ n
  rank : ∀ n δ, 0 ≤ δ →
    4 * (2 : ℝ) ^ k * (12 * MatrixRank.localityBudget δ (n + 1)) ^ 2 ≤ (upperError C δ n) ^ 2

private theorem exists_upper_budget {s : Seeds d k} (hs : Poly (fun n => ((s n).size : ℝ)))
    {v : ℝ} (hv : 0 ≤ v) : ∃ C, 0 ≤ C ∧ UpperBudget s v C := by
  let w := fun n => renderFactor s n * v
  let t := fun n : ℕ => 400 * (4 * (n : ℝ) + 4)
  let r := rankFactor k
  let h := fun n => w n + v + 102 + t n + (1 + r)
  have hw : Poly w := (render_factor_poly hs).mul (Poly.const v hv)
  have ht : Poly t := (Poly.const 400 (by norm_num)).mul
    (((Poly.const 4 (by norm_num)).mul Poly.natCast).add (Poly.const 4 (by norm_num)))
  have hr : 0 ≤ r := by dsimp [r, rankFactor]; positivity
  have hh : Poly h := (((hw.add (Poly.const v hv)).add (Poly.const 102 (by norm_num))).add ht).add
    (Poly.const _ (by positivity))
  obtain ⟨C, hC, hbound⟩ := Poly.exp hh
  have use_bound (n : ℕ) {z δ : ℝ} (hz : z ≤ h n) (hδ : 0 ≤ δ) :
      z * (256 : ℝ) ^ n * δ ≤ upperError C δ n :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hz (by positivity)).trans (hbound n)) hδ
  have pow_bound (n : ℕ) : (2 : ℝ) ^ n ≤ (256 : ℝ) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have at_two (n : ℕ) {z δ : ℝ} (hz : z ≤ h n) (hz₀ : 0 ≤ z) (hδ : 0 ≤ δ) :
      z * (2 : ℝ) ^ n * δ ≤ upperError C δ n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_bound n) hz₀) hδ).trans (use_bound n hz hδ)
  refine ⟨C, hC, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n δ hδ
    exact use_bound n (by dsimp only [h]; linarith [ht.nonneg n]) hδ
  · intro n δ hδ
    exact use_bound n (by dsimp only [h]; linarith [hw.nonneg n, ht.nonneg n]) hδ
  · intro n δ hδ
    have ho : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    calc
      _ = (6 + 96 * (2 : ℝ)^n) * δ := by
        unfold levelGramBudget
        rw [pow_add]
        ring
      _ ≤ 102 * (2 : ℝ)^n * δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      _ ≤ _ := at_two n (by dsimp only [h]; linarith [hw.nonneg n, ht.nonneg n]) (by norm_num) hδ
  · intro n δ hδ
    calc
      _ = t n * (2 : ℝ)^n * δ := by dsimp [MatrixCross.pinTransportBudget, MatrixGlobal.levelError, t]; ring
      _ ≤ _ := at_two n (by dsimp only [h]; linarith [hw.nonneg n]) (ht.nonneg n) hδ
  · intro n δ hδ
    let z := (2 : ℝ)^n * δ
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hsmall : (1 + r) * z ≤ upperError C δ n := by
      rw [← mul_assoc]
      exact at_two n (by dsimp only [h]; linarith [hw.nonneg n, ht.nonneg n]) (by positivity) hδ
    have hkey : 12 * MatrixRank.localityBudget δ (n+1) = 1536 * z := by
      dsimp [MatrixRank.localityBudget, z]
      rw [pow_succ, pow_succ]
      ring
    calc
      _ = r * z ^ 2 := by rw [hkey]; unfold r rankFactor; ring
      _ ≤ (1+r)^2 * z^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg r]) (sq_nonneg _)
      _ = ((1+r)*z)^2 := by ring
      _ ≤ _ := (sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ (1+r)*z).trans hsmall)).mpr hsmall

set_option maxHeartbeats 1000000 in
/-- The upper half of the clock lemma holds for any fixed printer whose seed
lists have polynomial size. The extraction uses the original ambient tuple
and one exponential base for all depths. -/
theorem clockUpper_of_prints [Fintype Q] [Fintype κ] {p : Fixed Q (Symbol d k) κ}
    {L : ℕ} {s : Seeds d k} (hp : Prints p L s)
    (hs : Poly (fun n => ((s n).size : ℝ))) : ClockUpper p L s := by
  obtain ⟨C, hC, hbudget⟩ := exists_upper_budget hs (scale_nonneg p L)
  refine ⟨C, hC, fun N x hx => ?_⟩
  let δ := delta p L x
  have hδ : 0 ≤ δ := delta_nonneg p L x
  let pins := Symbol.pins d k
  obtain ⟨clock, models, fractions, hrank⟩ := MatrixRank.exists_rank_levels pins p Symbol.types L x
    hp.positive (Symbol.valid d k) hx
  have hemit (n : ℕ) (row : List (Bool × List (Symbol d k))) (hrow : row ∈ MatrixRender.rows (s n)) :
      ‖MatrixPrintWords.eval (models n).model.X row‖ ≤ upperError C δ n := by
    obtain ⟨t, ht, h⟩ := hp.covers n row hrow
    have hb := (models n).printed_row (hp.path n) ht h
    have hsub := mul_le_mul_of_nonneg_left (suberror p L x)
      (mul_nonneg (scale_nonneg p L) (by positivity : 0 ≤ (256 : ℝ)^n))
    exact hb.trans (hsub.trans (hbudget.emitted n δ hδ))
  let M := fun n => MatrixCross.rowAt (models n) (models (n + 1))
  have hgrams n := MatrixCross.rowAt_norm_grams pins (models n) (models (n + 1))
  refine ⟨{
    E := clock.levels.E
    projection := clock.levels.projection
    orthogonal := clock.levels.orthogonal
    c := fun n => (models n).c
    A := fun n => (models n).model.X
    typed := fun n => (models n).letter_kind
    tests := fun n => levelTests_weaken (tests_of_model p L x hp (decodes_render s) (models n))
      (hbudget.tests n δ hδ)
    orientation := ?_
    emitted := hemit
    M := M
    opNorm := fun n => (hgrams n).1
    source := fun n => (hgrams n).2.1.trans (hbudget.grams n δ hδ)
    target := fun n => (hgrams n).2.2.trans (hbudget.grams n δ hδ)
    transport := ?_
    F := fun n j => fractions.F n j 0
    fraction_projection := fun n j => fractions.projection n j 0
    fraction_supported := fun n j => fractions.supported n j 0
    root_mass := ?_
    root_reward := ?_
    rank := fun n j => (hrank n j).trans (hbudget.rank n δ hδ) }⟩
  · intro n
    let A := (models n).model.X
    have ht := (models n).letter_kind
    have hU : Contraction (A .U) := (models n).valid.letter .U
    have hJ : Contraction (A .J) := (models n).valid.letter .J
    have hUrow := hemit n _ (MatrixRender.spell_mem_rows (s n) .inverseU)
    have hJrow := hemit n _ (MatrixRender.spell_mem_rows (s n) .inverseJ)
    exact ⟨(adjoint_error hU (ht .U)).trans (by
        simpa [MatrixRender.spell, MatrixPrintWords.word] using hUrow),
      (adjoint_error hJ (ht .J)).trans (by
        simpa [MatrixRender.spell, MatrixPrintWords.word] using hJrow)⟩
  · intro n i
    exact (MatrixCross.raw_bits_intertwine pins (Symbol.valid d k) hx
      (models n) (models (n + 1)) i).trans (hbudget.transport n δ hδ)
  · have hb := mul_le_mul_of_nonneg_left (suberror p L x) (by norm_num : (0 : ℝ) ≤ 6)
    calc
      _ ≤ _ := clock.root_rank
      _ ≤ 4 * (6 * δ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) (MatrixGlobal.error_nonneg p Symbol.types L (MatrixRank.globalAssignment x))) hb 2) (by norm_num)
      _ ≤ _ := by nlinarith only [sq_nonneg δ]
  · intro j
    have h := fractions.root_rank j
    have he : 64 * MatrixRank.localityBudget δ 0 ^ 2 = 262144 * δ ^ 2 := by
      unfold MatrixRank.localityBudget
      norm_num
      ring
    exact h.trans_eq he

#print axioms clockUpper_of_prints

/-- Increasing the ambient defect bound preserves all extraction data and
weakens each numerical estimate by the corresponding amount. -/
theorem ClockExtraction.mono {s : Seeds d k} {rewards : Fin d → Mat N} {δ δ' C : ℝ}
    (h : ClockExtraction s rewards δ C) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hle : δ ≤ δ') :
    Nonempty (ClockExtraction s rewards δ' C) := by
  have hη (n : ℕ) : upperError C δ n ≤ upperError C δ' n := by
    unfold upperError
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hη₀ (n : ℕ) : 0 ≤ upperError C δ n := by unfold upperError; positivity
  have hroot : 262144 * δ ^ 2 ≤ 262144 * δ' ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hle 2) (by norm_num)
  exact ⟨{
    E := h.E
    projection := h.projection
    orthogonal := h.orthogonal
    c := h.c
    A := h.A
    typed := h.typed
    tests := fun n => levelTests_weaken (h.tests n) (hη n)
    orientation := fun n => ⟨(h.orientation n).1.trans (hη n), (h.orientation n).2.trans (hη n)⟩
    emitted := fun n row hr => (h.emitted n row hr).trans (hη n)
    M := h.M
    opNorm := h.opNorm
    source := fun n => (h.source n).trans (hη n)
    target := fun n => (h.target n).trans (hη n)
    transport := fun n i => (h.transport n i).trans (hη n)
    F := h.F
    fraction_projection := h.fraction_projection
    fraction_supported := h.fraction_supported
    root_mass := h.root_mass.trans hroot
    root_reward := fun j => (h.root_reward j).trans hroot
    rank := fun n j => (h.rank n j).trans (pow_le_pow_left₀ (hη₀ n) (hη n) 2) }⟩

#print axioms ClockExtraction.mono

end Networks.MatrixSample
