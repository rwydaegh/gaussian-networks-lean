import Networks.RangeRelay
import Networks.RangeStages
import Networks.RangeExpose
import Networks.RangeNominal

/-!
# The program selector and its operational interface

The same closed convex set and table of heights serve every target.
The physical realization of the grid remains an explicit premise.
-/

noncomputable section

namespace Networks.Range

theorem universal_height : UniversalHeight height :=
  fun _ hP => exists_large_height_eq hP

def gridNumerator (q : GridIndex) : ℕ :=
  (gridDigitsEquiv q.1.1 q.2 q.1.2).val

def programTop (q : GridIndex) : ℝ := height q.1.1 (gridNumerator q)

def programBody := gridBody programTop

def SupportedTop (q : GridIndex) : Prop :=
  gridSegmentPoint q (programTop q) ∈ programBody ∧
  ∀ a : Fin 8 → ℝ,
    gridDistSq a (fun i => gridIndexPoint q i / 16) ≤ (gridDelta q.1.1 / 64) ^ 2 →
    ∀ p ∈ programBody, gridFunctional a p ≤ gridFunctional a (gridSegmentPoint q (programTop q))

theorem supported_top (q : GridIndex) : SupportedTop q :=
  ⟨gridSegmentPoint_mem_body programTop q ⟨(height_mem_Icc _ _).1, le_rfl⟩,
    fun a ha _ hp => gridBody_support programTop (fun _ => height_mem_Icc _ _) q a ha hp⟩

/-- The selected point is on the one fixed nine-coordinate body, even
though the core response and target are free to vary. -/
theorem Trial.supported_realization (t : Trial) (hr : t.Regular)
    (hu : SegmentUpperApprox t.rate) {A : ℝ} (hA : LeftCE A)
    (ha : t.response t.center < A) (N : ℕ) :
    ∃ q : GridIndex, N ≤ q.1.1 ∧ 0 < gridNumerator q ∧ SupportedTop q ∧
      t.rate q.1.1 (gridNumerator q) (programTop q) = A := by
  obtain ⟨h,hh,j,hj,hj',he⟩ := t.realizes hr hu universal_height hA ha (max 16 N)
  have hh16 := (le_max_left 16 N).trans hh
  let q : GridIndex := ⟨⟨h, (gridDigitsEquiv h hh16).symm ⟨j,hj'⟩⟩, hh16⟩
  have hn : gridNumerator q = j :=
    congrArg Fin.val ((gridDigitsEquiv h hh16).apply_symm_apply ⟨j,hj'⟩)
  refine ⟨q,(le_max_right 16 N).trans hh,hn.symm ▸ hj,supported_top q,?_⟩
  unfold programTop
  rw [hn]
  exact he

/-- Fixed topology, with the final cut disconnected exactly at zero.
This is a reduction to the physical family of grid rates. -/
theorem fixed_wiring_range {ι : Type} [Fintype ι] {w : Wiring ι}
    (hw : w.RealizesGrid height) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : RelayChannel ι, (w.atRate A).Fits H ∧ H.capacity = A ∧
      H.averageCapacity = A ∧ H.maximalCapacity = A :=
  Wiring.fixed_range universal_height hw A ha hl

end Networks.Range

