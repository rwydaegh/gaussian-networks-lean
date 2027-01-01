import Networks.RangeGridQR
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Order.Monotone

/-! Computable rational generators for the fixed nine-coordinate body. -/

noncomputable section

namespace Networks.Range

open Capacity Set
open Nat.Partrec (Code)

/-- The first eight coordinates are horizontal. The last coordinate is vertical. -/
def gridToNine : GridAmbient ≃L[ℝ] (Fin 9 → ℝ) where
  toFun x := Fin.snoc x.1 x.2
  invFun x := (Fin.init x, x (Fin.last 8))
  left_inv x := by
    apply Prod.ext
    · funext i
      exact Fin.snoc_castSucc (α := fun _ => ℝ) x.2 x.1 i
    · exact Fin.snoc_last (α := fun _ => ℝ) x.2 x.1
  right_inv x := Fin.snoc_init_self (α := fun _ => ℝ) x
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  map_smul' r x := by
    funext i
    cases i using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
        RingHom.id_apply]
  continuous_toFun := Continuous.finSnoc (A := fun _ => ℝ) continuous_fst continuous_snd
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last 8))

@[simp] theorem gridToNine_castSucc (x : GridAmbient) (i : Fin 8) :
    gridToNine x i.castSucc = x.1 i := Fin.snoc_castSucc (α := fun _ => ℝ) x.2 x.1 i

@[simp] theorem gridToNine_last (x : GridAmbient) : gridToNine x (Fin.last 8) = x.2 :=
  Fin.snoc_last (α := fun _ => ℝ) x.2 x.1

/-- The fixed body in the coordinate type used by the matrix game. -/
def programBody9 : Set (Fin 9 → ℝ) := gridToNine '' programBody

private abbrev Stage := (ℕ × ℕ) × (QCode × ℕ)

private def stageSite (p : Stage) : GridIndex := selectIndex 16 (by decide) p.1

private def stageCode (p : Stage) : QCode :=
  stageHeight ((stageSite p).1.1, gridNumerator (stageSite p), p.2.1, p.2.2)

private theorem stageCode_comp : Computable stageCode :=
  stageHeight_comp.comp <|
    ((selectIndex_level_comp 16 (by decide)).comp Computable.fst).pair <|
    ((selectIndex_numerator_comp 16 (by decide)).comp Computable.fst).pair Computable.snd

private def stagePoint (p : Stage) : GridAmbient := gridSegmentPoint (stageSite p) (stageCode p).val

private def heightsAt (h j : ℕ) : Set ℝ :=
  range fun s : QCode × ℕ => ((stageHeight (h, j, s.1, s.2)).val : ℝ)

private theorem stageHeight_zero (h j : ℕ) (k : QCode) : (stageHeight (h, j, k, 0)).val = 0 := by
  simp [stageHeight, Code.evaln]

private theorem stageHeight_val (h j : ℕ) (s : QCode × ℕ) :
    (stageHeight (h, j, s.1, s.2)).val = 0 ∨
      ∃ z, (stageHeight (h, j, s.1, s.2)).val = clipOutput z := by
  cases he : Code.evaln s.2 (program h) (Encodable.encode (h, j, s.1)) with
  | none =>
    left
    simp only [stageHeight, he, Option.map_none, Option.getD_none]
    change QCode.val (0, 0, 0) = 0
    norm_num [QCode.val]
  | some n =>
    let q := Denumerable.ofNat QCode n
    let zero : QCode := (0, 0, 0)
    let one : QCode := (1, 0, 0)
    refine Or.inr ⟨q.val, ?_⟩
    simp only [stageHeight, he, Option.map_some, Option.getD_some]
    change (bif decide (q.val < zero.val) then zero else
      bif decide (one.val < q.val) then one else q).val = _
    have h0 : zero.val = 0 := by norm_num [zero, QCode.val]
    have h1 : one.val = 1 := by norm_num [one, QCode.val]
    by_cases hlo : q.val < 0
    · simp [h0, hlo, clipOutput, max_eq_left (le_trans (min_le_right _ _) hlo.le)]
    · by_cases hhi : 1 < q.val
      · simp [h0, h1, hlo, hhi, clipOutput, min_eq_left hhi.le]
      · simp [h0, h1, hlo, hhi, clipOutput, min_eq_right (not_lt.mp hhi), max_eq_right (not_lt.mp hlo)]

private theorem heightsAt_bounds (h j : ℕ) : heightsAt h j ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨s, rfl⟩
  change ((stageHeight (h, j, s.1, s.2)).val : ℝ) ∈ Icc 0 1
  rcases stageHeight_val h j s with hz | ⟨z, hz⟩
  · simp [hz]
  · rw [hz]
    exact ⟨by exact_mod_cast (le_max_left 0 (min 1 z)),
      by exact_mod_cast (max_le zero_le_one (min_le_left (1 : ℚ) z))⟩

private theorem heightsAt_bddAbove (h j : ℕ) : BddAbove (heightsAt h j) :=
  ⟨1, fun _ hs => (heightsAt_bounds h j hs).2⟩

private theorem stageCode_mem_Icc (p : Stage) :
    ((stageCode p).val : ℝ) ∈ Icc 0 (programTop (stageSite p)) := by
  let q := stageSite p
  have hm : ((stageCode p).val : ℝ) ∈ heightsAt q.1.1 (gridNumerator q) := mem_range_self p.2
  refine ⟨(heightsAt_bounds _ _ hm).1, ?_⟩
  rw [programTop, height_eq_sSup_stageHeight]
  exact le_csSup (heightsAt_bddAbove _ _) hm

private theorem stagePoint_subset_segments : range stagePoint ⊆ gridSegments programTop := by
  rintro _ ⟨p, rfl⟩
  exact ⟨stageSite p, (stageCode p).val, stageCode_mem_Icc p, rfl⟩

private theorem stagePoint_grid (q : GridIndex) (s : QCode × ℕ) :
    stagePoint ((q.1.1, gridNumerator q), s) =
      gridSegmentPoint q (stageHeight (q.1.1, gridNumerator q, s.1, s.2)).val := by
  have hq := selectIndex_gridNumerator 16 (by decide) q q.2
  simp only [stagePoint, stageCode, stageSite, hq]

private theorem continuous_gridSegmentPoint (q : GridIndex) : Continuous (gridSegmentPoint q) := by
  apply Continuous.prodMk continuous_const
  change Continuous (fun z : ℝ => (3 / 4 - (∑ i, (gridIndexPoint q i)^2) / 32) + gridEpsilon q.1.1 * z)
  exact continuous_const.add (continuous_const.mul continuous_id)

private theorem top_mem_stageHull (q : GridIndex) :
    gridSegmentPoint q (programTop q) ∈ closure (convexHull ℝ (range stagePoint)) := by
  let S := heightsAt q.1.1 (gridNumerator q)
  have htop : programTop q ∈ closure S := by
    rw [programTop, height_eq_sSup_stageHeight]
    exact csSup_mem_closure (range_nonempty _) (heightsAt_bddAbove _ _)
  have hsub : S ⊆ (gridSegmentPoint q) ⁻¹' closure (convexHull ℝ (range stagePoint)) := by
    rintro z ⟨s, rfl⟩
    exact subset_closure (subset_convexHull ℝ _ ⟨_, stagePoint_grid q s⟩)
  exact closure_minimal hsub (isClosed_closure.preimage (continuous_gridSegmentPoint q)) htop

private theorem base_mem_stageHull (q : GridIndex) :
    gridSegmentPoint q 0 ∈ closure (convexHull ℝ (range stagePoint)) := by
  apply subset_closure
  apply subset_convexHull ℝ
  refine ⟨_, (stagePoint_grid q ((0, 0, 0), 0)).trans ?_⟩
  rw [stageHeight_zero, Rat.cast_zero]

private theorem segment_mem_stageHull (q : GridIndex) (z : ℝ) (hz : z ∈ Icc 0 (programTop q)) :
    gridSegmentPoint q z ∈ closure (convexHull ℝ (range stagePoint)) := by
  have htop : 0 ≤ programTop q := hz.1.trans hz.2
  by_cases ht : programTop q = 0
  · have hz' : z = 0 := le_antisymm (hz.2.trans_eq ht) hz.1
    exact hz' ▸ base_mem_stageHull q
  have hpos : 0 < programTop q := lt_of_le_of_ne htop (Ne.symm ht)
  let b := z / programTop q
  have hb₀ : 0 ≤ b := div_nonneg hz.1 htop
  have hb₁ : b ≤ 1 := (div_le_one hpos).2 hz.2
  have hmul : b * programTop q = z := div_mul_cancel₀ _ ht
  have hc := (convex_convexHull ℝ (range stagePoint)).closure
  have hmem := hc (base_mem_stageHull q) (top_mem_stageHull q) (sub_nonneg.mpr hb₁) hb₀
    (sub_add_cancel 1 b)
  convert hmem using 1
  apply Prod.ext
  · funext i
    change gridIndexPoint q i = (1 - b) * gridIndexPoint q i + b * gridIndexPoint q i
    ring
  · simp only [gridSegmentPoint, Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
    rw [mul_add, ← mul_assoc b, mul_comm b (gridEpsilon q.1.1), mul_assoc, hmul]
    ring

private theorem programBody_stageHull : programBody = closure (convexHull ℝ (range stagePoint)) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    apply convexHull_min _ (convex_convexHull ℝ (range stagePoint)).closure
    rintro _ ⟨q, z, hz, rfl⟩
    exact segment_mem_stageHull q z hz
  · exact closure_mono (convexHull_mono stagePoint_subset_segments)

private theorem stagePoint9_qr (i : Fin 9) : QR (fun p => gridToNine (stagePoint p) i) := by
  cases i using Fin.lastCases with
  | last =>
    simpa only [gridToNine_last, stagePoint, stageSite] using
      selectIndex_segment_qr 16 (by decide) (p := Prod.fst) Computable.fst (QR.code stageCode_comp)
  | cast i =>
    simpa only [gridToNine_castSucc, stagePoint, gridSegmentPoint, stageSite] using
      (selectIndex_point_qr 16 (by decide) i).comp (Computable.fst (β := QCode × ℕ))

private theorem stagePoint9_mem_Icc (p : Stage) (i : Fin 9) :
    gridToNine (stagePoint p) i ∈ Icc (0 : ℝ) 1 := by
  let q := stageSite p
  cases i using Fin.lastCases with
  | last =>
    have hz := stageCode_mem_Icc p
    have hz₁ : ((stageCode p).val : ℝ) ≤ 1 := hz.2.trans (height_mem_Icc _ _).2
    have hbase := Contact.base_height q
    have hmu : gridMu q.1.1 ≤ 1 / 2 := by
      simpa [gridMu] using gridMu_antitone (show 1 ≤ q.1.1 from (by decide : 1 ≤ 16).trans q.2)
    have hε : gridEpsilon q.1.1 ≤ 1 / 4 := by
      calc
        gridEpsilon q.1.1 ≤ (1 / 2 : ℝ)^5 := pow_le_pow_left₀ (gridMu_pos _).le hmu _
        _ ≤ 1 / 4 := by norm_num
    have hε₀ := (gridEpsilon_pos q.1.1).le
    rw [gridToNine_last]
    change (gridSegmentPoint q ((stageCode p).val : ℝ)).2 ∈ _
    have hshift : (gridSegmentPoint q ((stageCode p).val : ℝ)).2 =
        (gridSegmentPoint q 0).2 + gridEpsilon q.1.1 * (stageCode p).val := by simp [gridSegmentPoint]
    rw [hshift]
    constructor
    · exact (by linarith [hbase.1] : 0 ≤ (gridSegmentPoint q 0).2).trans
        (le_add_of_nonneg_right (mul_nonneg hε₀ hz.1))
    · linarith [hbase.2, (mul_le_of_le_one_right hε₀ hz₁).trans hε]
  | cast i =>
    have h := gridPoint_mem_Icc q.1.1 q.1.2 q.2 i
    rw [gridToNine_castSucc]
    exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1, h.2.trans (by norm_num)⟩

/-- The code-driven rational generators lie in the unit cube and their closed convex
hull is exactly the fixed body. -/
theorem programBody9_enumerable :
    ∃ g : ℕ → Fin 9 → QCode, (∀ j, Computable (fun i => g i j)) ∧
      (∀ i j, (g i j).val ∈ Icc (0 : ℚ) 1) ∧
      programBody9 = closure (convexHull ℝ (range fun i j => ((g i j).val : ℝ))) := by
  choose c hc hval using stagePoint9_qr
  let decode : ℕ → Stage := Denumerable.ofNat Stage
  refine ⟨fun i j => c j (decode i), fun j => (hc j).comp (Computable.ofNat Stage), ?_, ?_⟩
  · intro i j
    have h := stagePoint9_mem_Icc (decode i) j
    have heq : ((c j (decode i)).val : ℝ) = gridToNine (stagePoint (decode i)) j := hval j (decode i)
    rw [← heq] at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hrange : (range fun i j => ((c j (decode i)).val : ℝ)) = gridToNine '' range stagePoint := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, mem_range_self (decode i), funext (fun j => (hval j (decode i)).symm)⟩
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        refine ⟨Encodable.encode p, funext fun j => ?_⟩
        exact (hval j _).trans (by simp only [decode, Denumerable.ofNat_encode])
    rw [hrange, programBody9, programBody_stageHull]
    calc
      _ = closure (gridToNine '' convexHull ℝ (range stagePoint)) :=
        gridToNine.toHomeomorph.image_closure _
      _ = _ := congrArg closure (gridToNine.toLinearMap.image_convexHull _)

end Networks.Range
