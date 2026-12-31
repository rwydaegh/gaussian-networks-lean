import Networks.CoreModel
import Networks.Payload
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Integral.Average

/-!
Choose exact message alphabet sizes by independently translating a fixed
subset of each alphabet. Averaging over the translations retains the old
error bound. Every retained word has its original power bound.
-/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem uniform_permutation {M : Type*} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (e : Equiv.Perm M) :
    MeasurePreserving e (Fano.uniform M) (Fano.uniform M) := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_finite e) (measurableSet_singleton x)]
  rw [show e ⁻¹' {x} = {e.symm x} by
    ext a
    simp [Equiv.eq_symm_apply]]
  simp [Fano.uniform]

/-- View the alphabet as a finite cyclic group and add a fixed offset. -/
private def translate (M : Type*) [Fintype M] [Nonempty M]
    (j : Fin (Fintype.card M)) : Equiv.Perm M :=
  letI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin M).trans ((Equiv.addRight j).trans (Fintype.equivFin M).symm)

variable {ι : Type} [Fintype ι] {n : ℕ}

private def selectIndex (u : ι → User n) (size : ι → ℕ)
    (hle : ∀ i, size i ≤ Fintype.card (u i).M) (i : ι) (s : (u i).M)
    (a : Fin (size i)) : (u i).M :=
  translate (u i).M (Fin.castLE (hle i) a) s

omit [Fintype ι] in
private theorem selectIndex_injective (u : ι → User n) (size : ι → ℕ)
    (hle : ∀ i, size i ≤ Fintype.card (u i).M) (i : ι) (s : (u i).M) :
    Function.Injective (selectIndex u size hle i s) := by
  let : NeZero (Fintype.card (u i).M) := ⟨Fintype.card_ne_zero⟩
  intro a b hab
  change (Fintype.equivFin (u i).M).symm
      ((Fintype.equivFin (u i).M) s + Fin.castLE (hle i) a) =
      (Fintype.equivFin (u i).M).symm
      ((Fintype.equivFin (u i).M) s + Fin.castLE (hle i) b) at hab
  exact Fin.castLE_injective (hle i) (add_left_cancel ((Fintype.equivFin (u i).M).symm.injective hab))

private def restrictedUser (u : ι → User n) (size : ι → ℕ) (hpos : ∀ i, 0 < size i)
    (hle : ∀ i, size i ≤ Fintype.card (u i).M) (s : Messages u) (i : ι) : User n := by
  letI : NeZero (size i) := ⟨(hpos i).ne'⟩
  let inc := selectIndex u size hle i (s i)
  exact {
    M := Fin (size i)
    X := (u i).X ∘ inc
    decode := Function.invFun inc ∘ (u i).decode
    measurable_decode := (measurable_of_finite _).comp (u i).measurable_decode
  }

private theorem failure_measurable (H : ScalarIC ι) (u : ι → User n) :
    MeasurableSet {w | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i =>
    (measurableSet_eq_fun ((u i).measurable_decode.comp (H.measurable_received u i))
      ((measurable_pi_apply i).comp measurable_fst)).compl)

set_option maxHeartbeats 1300000 in
/-- With independent message alphabets, exact smaller cardinalities can be
enforced at each transmitter without degrading joint decoding error. -/
theorem restrict_core (H : ScalarIC ι) (u : ι → User n) (size : ι → ℕ)
    (hpos : ∀ i, 0 < size i) (hle : ∀ i, size i ≤ Fintype.card (u i).M)
    (hu : ∀ i, (u i).energy (H.power i : ℝ)) :
    ∃ v : ι → User n, (∀ i, (v i).energy (H.power i : ℝ)) ∧
      (∀ i, Fintype.card (v i).M = size i) ∧ H.jointError v ≤ H.jointError u := by
  classical
  let (i : ι) : NeZero (size i) := ⟨(hpos i).ne'⟩
  let V := (i : ι) → Fin (size i)
  let W := ι → Space n
  let μ := messages u
  let ν : Measure V := Measure.pi fun i => Fano.uniform (Fin (size i))
  let γ : Measure W := Measure.pi fun _ => stdGaussian (Space n)
  let shift (s : Messages u) (a : V) : Messages u := fun i => selectIndex u size hle i (s i) (a i)
  let F : Messages u × (V × W) → Sample u := fun p => (shift p.1 p.2.1, p.2.2)
  let Bad : Set (Sample u) := {w | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i}
  let TrialBad := F ⁻¹' Bad
  have hBad : MeasurableSet Bad := failure_measurable H u
  have hF : Measurable F := by
    let f : Messages u × V → Messages u := fun p => shift p.1 p.2
    exact ((measurable_of_finite f).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd
  have hTrialBad : MeasurableSet TrialBad := hF hBad
  have hShift (a : V) : MeasurePreserving (fun s => shift s a) μ μ := by
    have hi (i : ι) := uniform_permutation (translate (u i).M (Fin.castLE (hle i) (a i)))
    refine ⟨measurable_of_finite _, ?_⟩
    change (messages u).map (fun s i =>
      translate (u i).M (Fin.castLE (hle i) (a i)) (s i)) = messages u
    unfold messages
    rw [Measure.pi_map_pi (fun i => (hi i).measurable.aemeasurable)]
    simp only [MeasurePreserving.map_eq (hi _)]
  have hmean : μ.prod (ν.prod γ) TrialBad = law u Bad := by
    rw [Measure.prod_apply_symm hTrialBad]
    have hsections (p : V × W) :
        μ ((fun s => (s, p)) ⁻¹' TrialBad) = μ ((fun s => (s, p.2)) ⁻¹' Bad) := by
      change μ ((fun s => shift s p.1) ⁻¹' ((fun s => (s, p.2)) ⁻¹' Bad)) = _
      exact (hShift p.1).measure_preimage (measurable_prodMk_right hBad).nullMeasurableSet
    simp_rw [hsections]
    change (∫⁻ p, μ ((fun s => (s, p.2)) ⁻¹' Bad) ∂ν.prod γ) = μ.prod γ Bad
    rw [Measure.prod_apply_symm hBad]
    exact measurePreserving_snd.lintegral_comp (measurable_measure_prodMk_right hBad)
  obtain ⟨s, hs⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν.prod γ) hTrialBad).aemeasurable
  rw [← Measure.prod_apply hTrialBad, hmean] at hs
  let v : ι → User n := restrictedUser u size hpos hle s
  refine ⟨v, fun i a => hu i (selectIndex u size hle i (s i) a), ?_, ?_⟩
  · intro i
    exact Fintype.card_fin _
  · have hsmall : {w | ∃ i, (v i).decode (H.received v i w) ≠ w.1 i} ⊆
        (fun w => (s, w)) ⁻¹' TrialBad := by
      intro w hw
      obtain ⟨i, hi⟩ := hw
      refine ⟨i, ?_⟩
      intro hc
      apply hi
      change Function.invFun (selectIndex u size hle i (s i))
        ((u i).decode (H.received u i (F (s, w)))) = w.1 i
      rw [hc]
      exact Function.leftInverse_invFun (selectIndex_injective u size hle i (s i)) _
    exact ENNReal.toReal_mono (measure_ne_top (law u) Bad) ((measure_mono hsmall).trans hs)

/-- Rates strictly backed off from each positive core coordinate are attainable
with precisely the integer binary lengths used by the parity allocation. -/
theorem exact_core {k : ℕ} (H : ScalarIC (Fin k)) {c r : Fin k → ℝ}
    (hc : c ∈ H.region)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ c i ∧ (0 < c i → r i < c i))
    {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : Fin k → User n,
      (∀ i, (u i).energy (H.power i : ℝ)) ∧
      (∀ i, Fintype.card (u i).M = 2 ^ floorPayloadLength n (r i)) ∧ H.jointError u ≤ ε := by
  classical
  let margin : Option (Fin k) → ℝ := fun i =>
    i.elim ε (fun j => if 0 < c j then c j - r j else ε)
  let δ := (Finset.univ : Finset (Option (Fin k))).inf' Finset.univ_nonempty margin
  have hδ_le (i) : δ ≤ margin i := Finset.inf'_le _ (Finset.mem_univ i)
  have hδ : 0 < δ := by
    apply (Finset.lt_inf'_iff _).mpr
    intro i _
    cases i with
    | none => exact he
    | some j =>
      dsimp [margin]
      split
      · rename_i h
        exact sub_pos.mpr ((hr j).2.2 h)
      · exact he
  obtain ⟨n, hn, hN, u, hu, hrate, herror⟩ := hc.2 δ hδ N
  let s := fun i => 2 ^ floorPayloadLength n (r i)
  have hs_pos (i) : 0 < s i := by positivity
  have hs_le (i) : s i ≤ Fintype.card (u i).M := by
    by_cases hp : 0 < c i
    · have hδi := hδ_le (some i)
      simp [margin, hp] at hδi
      have hR : payloadRate n (floorPayloadLength n (r i)) ≤ (u i).rate :=
        (floorPayloadLength_bounds hn (hr i).1).2.trans
          ((le_sub_comm.mp hδi).trans (hrate i))
      rw [← payloadRate_log_card (show s i = 2 ^ floorPayloadLength n (r i) from rfl),
        User.rate, div_le_div_iff_of_pos_right (by exact_mod_cast hn : 0 < (n : ℝ)),
        Real.log_le_log_iff (by exact_mod_cast hs_pos i : (0 : ℝ) < s i)
          (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (u i).M)] at hR
      exact_mod_cast hR
    · have hr0 : r i = 0 := le_antisymm ((hr i).2.1.trans (le_of_not_gt hp)) (hr i).1
      simpa [s, hr0, floorPayloadLength] using (Nat.succ_le_of_lt (Fintype.card_pos (α := (u i).M)))
  obtain ⟨v, hv, hsize, herr⟩ := H.restrict_core u s hs_pos hs_le hu
  exact ⟨n, hn, hN, v, hv, hsize, herr.trans (herror.trans (hδ_le none))⟩

end Networks.ScalarIC
