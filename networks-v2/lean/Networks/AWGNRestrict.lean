import Letters.Operational
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.MeasureTheory.Integral.Average

/-!
A distribution on a smaller alphabet can come from an arbitrary map on a
uniform finite source. Averaging the restriction of a uniform AWGN code
over cyclic shifts gives a shift with the original error bound. Each
retained codeword satisfies the original per-message energy bound.
-/

noncomputable section

namespace Networks.Parity

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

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

private def selectIndex {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (h : Fintype.card A ≤ Fintype.card B) (s : B) (a : A) : B :=
  translate B (Fin.castLE h (Fintype.equivFin A a)) s

private theorem selectIndex_injective {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (h : Fintype.card A ≤ Fintype.card B) (s : B) :
    Function.Injective (selectIndex h s) := by
  let : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  intro a b hab
  change (Fintype.equivFin B).symm ((Fintype.equivFin B) s +
      Fin.castLE h (Fintype.equivFin A a)) =
    (Fintype.equivFin B).symm ((Fintype.equivFin B) s +
      Fin.castLE h (Fintype.equivFin A b)) at hab
  exact (Fintype.equivFin A).injective
    (Fin.castLE_injective h (add_left_cancel ((Fintype.equivFin B).symm.injective hab)))

set_option maxHeartbeats 1300000 in
/-- Restrict a uniform direct AWGN code to the required alphabet, even when
the new input on that alphabet is induced by a many-to-one map. -/
theorem awgn_restrict {n : ℕ} (u v : User n) {P ε : ℝ} (hu : u.energy P)
    (he : u.error v 0 ≤ ε) {M A : Type} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (a : M → A)
    (ha : Fintype.card A ≤ Fintype.card u.M) :
    ∃ (x : A → Space n) (d : Space n → A),
      (∀ i, ‖x i‖ ^ 2 ≤ n * P) ∧ Measurable d ∧
        ((Fano.uniform M).prod (stdGaussian (Space n))).real
          {w | d (x (a w.1) + w.2) ≠ a w.1} ≤ ε := by
  classical
  let W := Space n
  let μ := Fano.uniform u.M
  let ν := Fano.uniform M
  let γ := stdGaussian W
  let inc (s : u.M) (i : A) := selectIndex ha s i
  let F : u.M × (M × W) → u.M × W := fun p => (inc p.1 (a p.2.1), p.2.2)
  let Bad : Set (u.M × W) := {w | u.decode (u.X w.1 + w.2) ≠ w.1}
  let TrialBad := F ⁻¹' Bad
  have hBad : MeasurableSet Bad := by
    have huX : Measurable u.X := measurable_of_finite _
    exact (measurableSet_eq_fun
      (u.measurable_decode.comp ((huX.comp measurable_fst).add measurable_snd))
      measurable_fst).compl
  have hDirect : (μ.prod γ).real Bad = u.error v 0 := by
    have hProj : MeasurePreserving (fun w : (u.M × v.M) × W => (w.1.1, w.2))
        (((Fano.uniform u.M).prod (Fano.uniform v.M)).prod γ) (μ.prod γ) :=
      measurePreserving_fst.prod (MeasurePreserving.id γ)
    unfold User.error
    simp only [zero_smul, add_zero]
    exact (congrArg ENNReal.toReal (hProj.measure_preimage hBad.nullMeasurableSet)).symm
  have hF : Measurable F := by
    let f : u.M × M → u.M := fun p => inc p.1 (a p.2)
    exact ((measurable_of_finite f).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd
  have hTrialBad : MeasurableSet TrialBad := hF hBad
  have hShift (m : M) : MeasurePreserving (fun s => inc s (a m)) μ μ :=
    uniform_permutation (translate u.M (Fin.castLE ha (Fintype.equivFin A (a m))))
  have hmean : μ.prod (ν.prod γ) TrialBad = μ.prod γ Bad := by
    rw [Measure.prod_apply_symm hTrialBad]
    have hsections (p : M × W) :
        μ ((fun s => (s, p)) ⁻¹' TrialBad) = μ ((fun s => (s, p.2)) ⁻¹' Bad) := by
      change μ ((fun s => inc s (a p.1)) ⁻¹' ((fun s => (s, p.2)) ⁻¹' Bad)) = _
      exact (hShift p.1).measure_preimage (measurable_prodMk_right hBad).nullMeasurableSet
    simp_rw [hsections]
    change (∫⁻ p, μ ((fun s => (s, p.2)) ⁻¹' Bad) ∂ν.prod γ) = μ.prod γ Bad
    rw [Measure.prod_apply_symm hBad]
    exact measurePreserving_snd.lintegral_comp (measurable_measure_prodMk_right hBad)
  obtain ⟨s, hs⟩ := exists_le_lintegral (μ := μ)
    (measurable_measure_prodMk_left (ν := ν.prod γ) hTrialBad).aemeasurable
  rw [← Measure.prod_apply hTrialBad, hmean] at hs
  let x : A → W := u.X ∘ inc s
  let d : W → A := Function.invFun (inc s) ∘ u.decode
  refine ⟨x, d, fun i => hu (inc s i), (measurable_of_finite _).comp u.measurable_decode, ?_⟩
  have hsmall : {w | d (x (a w.1) + w.2) ≠ a w.1} ⊆
      (fun w : M × W => (s, w)) ⁻¹' TrialBad := by
    intro w hw hc
    apply hw
    change Function.invFun (inc s) (u.decode (u.X (inc s (a w.1)) + w.2)) = a w.1
    change u.decode (u.X (inc s (a w.1)) + w.2) = inc s (a w.1) at hc
    rw [hc]
    exact Function.leftInverse_invFun (selectIndex_injective ha s) _
  exact (ENNReal.toReal_mono (measure_ne_top (μ.prod γ) Bad) ((measure_mono hsmall).trans hs)).trans
    (hDirect.le.trans he)

end Networks.Parity
