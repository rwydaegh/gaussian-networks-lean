import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Finset.Fin

namespace Networks.NoisyCover

open MeasureTheory

/-- Scan the proposal labels in increasing order and return the first accepted label. -/
def firstAccepted {n : ℕ} (accept : Fin n → Bool) : Option (Fin n) :=
  if h : (Finset.univ.filter fun i => accept i = true).Nonempty then
    some (Finset.min' _ h)
  else none

theorem firstAccepted_eq_some_iff {n : ℕ} {accept : Fin n → Bool} {i : Fin n} :
    firstAccepted accept = some i ↔ accept i = true ∧ ∀ j < i, accept j = false := by
  classical
  let candidates := Finset.univ.filter fun j => accept j = true
  have mem_candidates (j : Fin n) : j ∈ candidates ↔ accept j = true := by
    simp [candidates]
  change (if h : candidates.Nonempty then some (candidates.min' h) else none) = some i ↔ _
  split_ifs with h
  · constructor
    · intro hi
      have hmin : candidates.min' h = i := Option.some.inj hi
      refine ⟨(mem_candidates i).mp (hmin ▸ candidates.min'_mem h), ?_⟩
      intro j hj
      cases haccept : accept j
      · rfl
      · have : candidates.min' h ≤ j := candidates.min'_le j ((mem_candidates j).mpr haccept)
        exact (not_le_of_gt hj (hmin ▸ this)).elim
    · rintro ⟨hi, hprior⟩
      have hselected := (mem_candidates _).mp (candidates.min'_mem h)
      have hle := candidates.min'_le _ ((mem_candidates i).mpr hi)
      have hge : i ≤ candidates.min' h := by
        by_contra! hlt
        rw [hprior _ hlt] at hselected
        cases hselected
      exact congrArg some (le_antisymm hle hge)
  · constructor
    · intro hi
      cases hi
    · rintro ⟨hi, _⟩
      exact (h ⟨i, (mem_candidates i).mpr hi⟩).elim

theorem firstAccepted_eq_none_iff {n : ℕ} {accept : Fin n → Bool} :
    firstAccepted accept = none ↔ ∀ i, accept i = false := by
  classical
  let candidates := Finset.univ.filter fun j => accept j = true
  have mem_candidates (j : Fin n) : j ∈ candidates ↔ accept j = true := by
    simp [candidates]
  change (if h : candidates.Nonempty then some (candidates.min' h) else none) = none ↔ _
  split_ifs with h
  · have hm := (mem_candidates _).mp (candidates.min'_mem h)
    constructor
    · intro he
      cases he
    · intro he
      rw [he _] at hm
      cases hm
  · constructor
    · intro _ i
      cases hi : accept i
      · rfl
      · exact (h ⟨i, (mem_candidates i).mpr hi⟩).elim
    · intro _
      rfl

theorem measurableSet_firstAccepted_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {accept : Ω → Fin n → Bool} (haccept : ∀ j, Measurable fun ω => accept ω j)
    (result : Option (Fin n)) : MeasurableSet {ω | firstAccepted (accept ω) = result} := by
  have hMark (j : Fin n) (b : Bool) : MeasurableSet {ω | accept ω j = b} :=
    haccept j (measurableSet_singleton b)
  cases result with
  | none =>
    have he : {ω | firstAccepted (accept ω) = none} = ⋂ j, {ω | accept ω j = false} := by
      ext ω
      simp [firstAccepted_eq_none_iff]
    rw [he]
    exact MeasurableSet.iInter fun j => hMark j false
  | some i =>
    have he : {ω | firstAccepted (accept ω) = some i} =
        {ω | accept ω i = true} ∩ ⋂ j : {j // j < i}, {ω | accept ω j = false} := by
      ext ω
      simp [firstAccepted_eq_some_iff]
    rw [he]
    exact (hMark i true).inter (MeasurableSet.iInter fun j => hMark j false)

/-- Removing candidates earlier rejected or later inspected preserves a successful selection
provided the selected label is kept. -/
theorem firstAccepted_filter_eq {n : ℕ} {accept : Fin n → Bool} {i : Fin n}
    (keep : Fin n → Bool) (hi : firstAccepted accept = some i) (hkeep : keep i = true) :
    firstAccepted (fun j => keep j && accept j) = some i := by
  obtain ⟨hi, hj⟩ := firstAccepted_eq_some_iff.mp hi
  exact firstAccepted_eq_some_iff.mpr ⟨by simp [hkeep, hi], fun j hlt => by simp [hj j hlt]⟩

end Networks.NoisyCover
