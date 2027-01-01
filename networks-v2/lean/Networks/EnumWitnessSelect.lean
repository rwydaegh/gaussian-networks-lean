import Networks.EnumClip

/-!
Select a value specified by a finite family of tests. Ties are harmless
when overlapping tests prescribe the same value. The selection only
depends on the outcomes of the tests.
-/

noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory
open scoped Classical

variable {P X Y : Type}

private def chooseValue (v : P → Y) (d : Y) (mask : P → Bool) : Y :=
  if h : ∃ p, mask p = true then v h.choose else d

def selectValue (T : P → Set X) (v : P → Y) (d : Y) (x : X) : Y :=
  chooseValue v d (fun p => if x ∈ T p then true else false)

theorem measurable_selectValue [Fintype P] [MeasurableSpace X] [MeasurableSpace Y]
    {T : P → Set X} (v : P → Y) (d : Y) (hT : ∀ p, MeasurableSet (T p)) :
    Measurable (selectValue T v d) :=
  (measurable_of_finite (chooseValue v d)).comp (Measurable.of_eval fun p =>
    Measurable.ite (hT p) measurable_const measurable_const)

theorem selectValue_congr {T : P → Set X} (v : P → Y) (d : Y) {x y : X}
    (h : ∀ p, x ∈ T p ↔ y ∈ T p) :
    selectValue T v d x = selectValue T v d y := by
  unfold selectValue
  apply congrArg (chooseValue v d)
  funext p
  simp only [h p]

theorem selectValue_eq {T : P → Set X} {v : P → Y} (d : Y) {p : P} {x : X}
    (hp : x ∈ T p) (hc : ∀ q, x ∈ T q → v q = v p) :
    selectValue T v d x = v p := by
  have h : ∃ q, (if x ∈ T q then true else false) = true := ⟨p, by simp [hp]⟩
  unfold selectValue chooseValue
  rw [dite_eq_left h]
  exact hc h.choose (by simpa using h.choose_spec)

end Networks.Enum
