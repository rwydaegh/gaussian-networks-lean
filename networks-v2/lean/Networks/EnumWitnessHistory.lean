import Networks.EnumWitnessSelect

/-!
Each relay symbol reads only earlier coordinates of its received word.
All assignments outside the prescribed histories are made measurable
by finite selection. Clipping guarantees power on every history.
-/

noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {P : Type} {n : ℕ}

def tests (T : P → Fin n → Set ℝ) (A : Fin n → Prop) (p : P) : Set (Space n) :=
  {y | ∀ s, A s → y s ∈ T p s}

theorem measurable_tests {T : P → Fin n → Set ℝ} (A : Fin n → Prop)
    (hT : ∀ p s, MeasurableSet (T p s)) (p : P) :
    MeasurableSet (tests T A p) := by
  have he : tests T A p =
      ⋂ s : Fin n, ⋂ (_ : A s), {y : Space n | y s ∈ T p s} := by
    ext y
    simp [tests]
  rw [he]
  refine MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => ?_
  exact (EuclideanSpace.proj s : Space n →L[ℝ] ℝ).measurable (hT p s)

def historyWord (T : P → Fin n → Set ℝ) (v : P → Space n) (y : Space n) : Space n :=
  WithLp.toLp 2 (fun t => selectValue (tests T (· < t)) (fun p => v p t) 0 y)

theorem measurable_historyWord [Fintype P] {T : P → Fin n → Set ℝ} (v : P → Space n)
    (hT : ∀ p s, MeasurableSet (T p s)) :
    Measurable (historyWord T v) :=
  (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun t =>
    measurable_selectValue (fun p => v p t) 0 (measurable_tests _ hT))

theorem historyWord_strict (T : P → Fin n → Set ℝ) (v : P → Space n)
    (t : Fin n) (x y : Space n) (h : ∀ s < t, x s = y s) :
    historyWord T v x t = historyWord T v y t := by
  apply selectValue_congr (T := tests T (· < t)) (fun p => v p t) 0 (x := x) (y := y)
  intro p
  constructor
  · intro hx s hs
    rw [← h s hs]
    exact hx s hs
  · intro hy s hs
    rw [h s hs]
    exact hy s hs

theorem clip_historyWord_eq {T : P → Fin n → Set ℝ} {v : P → Space n} {p : P}
    {y : Space n} (hp : ∀ s, y s ∈ T p s)
    (hc : ∀ t q, (∀ s < t, y s ∈ T q s) → v q t = v p t)
    (he : ‖v p‖ ^ 2 ≤ (n : ℝ)) :
    clip (historyWord T v y) = v p := by
  have hv : historyWord T v y = v p := by
    ext t
    exact selectValue_eq (T := tests T (· < t)) (v := fun q => v q t) 0
      (p := p) (x := y) (fun s _ => hp s) (hc t)
  rw [hv, clip_eq he]

end Networks.Enum
