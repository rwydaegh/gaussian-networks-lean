import Mathlib.MeasureTheory.Constructions.Pi

/-!
Comparison of the true and ideal paths. At each step the true path may
use the whole past to choose which row of a fresh table to inspect.
The proof replaces one output at a time, keeping later outputs ideal.
-/

noncomputable section

namespace Networks.NoisyTrajectory

open MeasureTheory Function Set
open scoped ENNReal Classical

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
  (Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (Q i)]

/-- Replacing one coordinate by a fresh copy leaves the table law invariant. -/
theorem resample [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun z : (∀ j, Ω j) × Ω i => update z.1 i z.2)
      ((Measure.pi P).prod (P i)) (Measure.pi P) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  let t (j : ι) : Set (Ω j) := if j = i then univ else s j
  have he : (fun z : (∀ j, Ω j) × Ω i => update z.1 i z.2) ⁻¹' univ.pi s =
      (univ.pi t) ×ˢ s i := by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [t, hj]
      · simpa [t, hj] using h j
    · rintro ⟨h, hx⟩ j
      by_cases hj : j = i
      · subst j
        simpa using hx
      · simpa [t, hj] using h j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), he,
    Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => P j (s j)) (Finset.mem_univ i)]
  simp only [show t i = univ by simp [t], measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]

/-- At fixed values of all other coordinates compare the two sections.
This version integrates out a replacement even if the rest of the table
has a different type in each coordinate. -/
theorem resample_le [DecidableEq ι] (i : ι) {A C : Set (∀ j, Ω j)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (ε : ℝ≥0∞)
    (h : ∀ z, P i (update z i ⁻¹' A) ≤ P i (update z i ⁻¹' C) + ε) :
    Measure.pi P A ≤ Measure.pi P C + ε := by
  have hp := resample P i
  rw [← hp.measure_preimage hA.nullMeasurableSet, ← hp.measure_preimage hC.nullMeasurableSet,
    Measure.prod_apply (hp.measurable hA), Measure.prod_apply (hp.measurable hC)]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rfl

/-- At stage `i` only the coordinates with smaller rank may affect the
selection rule. Ties are allowed for simultaneous independent relays. -/
theorem causal_le [DecidableEq ι] (rank : ι → ℕ)
    (read : (∀ i, Ω i) → ∀ i, X i) (hm : Measurable read)
    (hpast : ∀ (i j : ι), j ≠ i → rank j ≤ rank i →
      ∀ w y, read (update w i y) j = read w j)
    (ε : ι → ℝ≥0∞)
    (hone : ∀ i w (s : Set (X i)), MeasurableSet s →
      P i {y | read (update w i y) i ∈ s} ≤ Q i s + ε i)
    {A : Set (∀ i, X i)} (hA : MeasurableSet A) :
    Measure.pi P (read ⁻¹' A) ≤ Measure.pi Q A + ∑ i, ε i := by
  let R (i : ι) := (P i).prod (Q i)
  let Z := ∀ i, Ω i × X i
  let left (z : Z) := fun i => (z i).1
  let right (z : Z) := fun i => (z i).2
  have hl : MeasurePreserving left (Measure.pi R) (Measure.pi P) :=
    measurePreserving_pi R P (fun _ => measurePreserving_fst)
  have hr : MeasurePreserving right (Measure.pi R) (Measure.pi Q) :=
    measurePreserving_pi R Q (fun _ => measurePreserving_snd)
  let H (S : Finset ι) (z : Z) (j : ι) := if j ∈ S then read (left z) j else right z j
  have hH (S : Finset ι) : Measurable (H S) := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j ∈ S
    · simpa only [H, hj, comp_def, ↓reduceIte] using
        (measurable_pi_apply j).comp (hm.comp hl.measurable)
    · simpa only [H, hj, comp_def, ↓reduceIte] using (measurable_pi_apply j).comp hr.measurable
  have hstep (i : ι) (S : Finset ι) (hi : i ∉ S) (hle : ∀ j ∈ S, rank j ≤ rank i) :
      Measure.pi R (H (insert i S) ⁻¹' A) ≤ Measure.pi R (H S ⁻¹' A) + ε i := by
    refine resample_le R i (hH _ hA) (hH _ hA) _ fun z => ?_
    let s := update (H S z) i ⁻¹' A
    have hs : MeasurableSet s := measurable_update _ hA
    have hh (y : Ω i × X i) : left (update z i y) = update (left z) i y.1 := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [left]
      · simp [left, hj]
    have he (y : Ω i × X i) (j : ι) (hj : j ≠ i) :
        H S (update z i y) j = H S z j := by
      by_cases h : j ∈ S
      · simp only [H, h, ↓reduceIte, hh, hpast i j hj (hle j h)]
      · simp [H, h, right, hj]
    have ha (y : Ω i × X i) : H (insert i S) (update z i y) =
        update (H S z) i (read (update (left z) i y.1) i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [H, hh]
      · simpa [H, hj] using he y j hj
    have hc (y : Ω i × X i) : H S (update z i y) = update (H S z) i y.2 := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [H, hi, right]
      · simpa [hj] using he y j hj
    have ha' : update z i ⁻¹' (H (insert i S) ⁻¹' A) =
        Prod.fst ⁻¹' {y : Ω i | read (update (left z) i y) i ∈ s} := by
      ext y
      simp only [mem_preimage, ha, mem_ofPred, s]
    have hc' : update z i ⁻¹' (H S ⁻¹' A) = Prod.snd ⁻¹' s := by
      ext y
      simp only [mem_preimage, hc, s]
    have ht : MeasurableSet {y : Ω i | read (update (left z) i y) i ∈ s} :=
      ((measurable_pi_apply i).comp (hm.comp (measurable_update _))) hs
    rw [ha', hc']
    unfold R
    rw [measurePreserving_fst.measure_preimage ht.nullMeasurableSet,
      measurePreserving_snd.measure_preimage hs.nullMeasurableSet]
    exact hone i (left z) s hs
  have hb (S : Finset ι) :
      Measure.pi R (H S ⁻¹' A) ≤ Measure.pi Q A + ∑ i ∈ S, ε i := by
    induction S using Finset.induction_on_max_value rank with
    | empty =>
      have he : H ∅ = right := by funext z j; simp [H]
      rw [he, hr.measure_preimage hA.nullMeasurableSet, Finset.sum_empty, add_zero]
    | insert i S hi hle ih =>
      refine (hstep i S hi hle).trans ((add_le_add ih le_rfl).trans_eq ?_)
      rw [Finset.sum_insert hi, add_assoc, add_comm _ (ε i)]
  have he : H Finset.univ = read ∘ left := by funext z j; simp [H]
  have h := hb Finset.univ
  rw [he, preimage_comp, hl.measure_preimage (hm hA).nullMeasurableSet] at h
  exact h

/-- Comparison for independently selected relay descriptions, conditional on
the transmitted words and all the channel noises. -/
theorem simultaneous_le (read : ∀ i, Ω i → X i) (hm : ∀ i, Measurable (read i))
    (ε : ι → ℝ≥0∞)
    (hone : ∀ i (s : Set (X i)), MeasurableSet s → P i (read i ⁻¹' s) ≤ Q i s + ε i)
    {A : Set (∀ i, X i)} (hA : MeasurableSet A) :
    Measure.pi P {w | (fun i => read i (w i)) ∈ A} ≤ Measure.pi Q A + ∑ i, ε i := by
  refine causal_le P Q (fun _ => 0) (fun w i => read i (w i))
    (Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)) ?_ ε ?_ hA
  · intro i j hj _ w y
    simp [hj]
  · intro i w s hs
    simp only [update_self]
    exact hone i s hs

section Blocks

variable {W Y S : Type*} [MeasurableSpace W] [MeasurableSpace Y]
    {b : ℕ} (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

omit [MeasurableSpace W] in
/-- The state before a block is unchanged by a replacement in that block
or in a later one. `state` may be defined by an operational simulation. -/
theorem state_update (state : (Fin (b+1) → W) → Fin (b+1) → S)
    (initial : S) (step : Fin (b+1) → S → W → S)
    (h0 : ∀ w, state w 0 = initial)
    (hs : ∀ w (j : Fin b), state w j.succ = step j.castSucc (state w j.castSucc) (w j.castSucc))
    (i j : Fin (b+1)) (h : j ≤ i) (w : Fin (b+1) → W) (y : W) :
    state (update w i y) j = state w j := by
  induction j using Fin.induction with
  | zero => rw [h0, h0]
  | succ j ih =>
    have hj : j.castSucc < i := lt_of_lt_of_le Fin.castSucc_lt_succ h
    rw [hs, hs, ih hj.le, update_of_ne hj.ne]

/-- Each true block reads fresh random rows at the labels sent in its
predecessor. The first state is fixed. A uniform one-block error bounds
the difference of probabilities of *every* measurable path event. -/
theorem blocks_le (state : (Fin (b+1) → W) → Fin (b+1) → S)
    (initial : S) (step : Fin (b+1) → S → W → S)
    (h0 : ∀ w, state w 0 = initial)
    (hs : ∀ w (j : Fin b), state w j.succ = step j.castSucc (state w j.castSucc) (w j.castSucc))
    (read : Fin (b+1) → S → W → Y)
    (hm : Measurable fun w j => read j (state w j) (w j))
    (ε : ℝ≥0∞)
    (hone : ∀ j t (s : Set Y), MeasurableSet s → μ (read j t ⁻¹' s) ≤ ν s + ε)
    {A : Set (Fin (b+1) → Y)} (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin (b+1) => μ)) {w | (fun j => read j (state w j) (w j)) ∈ A}
      ≤ (Measure.pi (fun _ : Fin (b+1) => ν)) A + (↑(b+1 : ℕ) : ℝ≥0∞) * ε := by
  have he : (∑ _j : Fin (b+1), ε) = (↑(b+1 : ℕ) : ℝ≥0∞) * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← he]
  refine causal_le (Ω := fun _ : Fin (b+1) => W) (X := fun _ => Y)
    (fun _ => μ) (fun _ => ν) Fin.val (fun w j => read j (state w j) (w j))
    hm ?_ (fun _ => ε) ?_ hA
  · intro i j hj hle w y
    rw [state_update state initial step h0 hs i j hle, update_of_ne hj]
  · intro i w s hms
    simp only [state_update state initial step h0 hs i i le_rfl, update_self]
    exact hone i (state w i) s hms

end Blocks

end Networks.NoisyTrajectory
