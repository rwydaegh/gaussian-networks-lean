import Networks.RangeCalibration
import Networks.RangeInverse

/-! The selected height is defined by a program before the numerator is chosen. -/

noncomputable section

namespace Networks.Range

open Filter

def Trial.Regular (t : Trial) : Prop :=
  ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, 0 < j → j < 2 ^ (8 * h) →
    ContinuousOn (t.rate h j) (Set.Icc 0 1) ∧ StrictMonoOn (t.rate h j) (Set.Icc 0 1)

/-- For each height threshold, the *same* level works for every numerator.
Thus choosing a numerator after the program introduces no circularity. -/
theorem Trial.select (t : Trial) (hr : t.Regular) {A : ℝ} (ha : t.response t.center < A)
    (z : ℕ → ℕ → ℝ)
    (hz : ∀ H : ℕ, ∃ h ≥ H, ∀ j : ℕ, 0 < j → j < 2 ^ (8 * h) → z h j =
      sSup (insert 0 {x : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ t.rate h j q < A ∧ x = (q : ℝ)}))
    (N : ℕ) :
    ∃ h ≥ N, ∃ j : ℕ, 0 < j ∧ j < 2 ^ (8 * h) ∧ t.rate h j (z h j) = A := by
  obtain ⟨H,hH⟩ := eventually_atTop.1 (((t.eventually_crosses ha).and hr).and
    (eventually_ge_atTop N))
  obtain ⟨h,hh,he⟩ := hz H
  obtain ⟨⟨⟨j,hj,hj',hl,hu⟩,hreg⟩,hN⟩ := hH h hh
  obtain ⟨hc,hm⟩ := hreg j hj hj'
  exact ⟨h,hN,j,hj,hj',(congrArg (t.rate h j) (he j hj hj')).trans
    (inverse_of_lower_tests hc hm hl hu)⟩

end Networks.Range

