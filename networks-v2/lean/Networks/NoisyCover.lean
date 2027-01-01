import Networks.NoisyCoverSelect
import Mathlib.MeasureTheory.Measure.Sub

namespace Networks.NoisyCover

open Set MeasureTheory
open scoped BigOperators ENNReal Function

variable {α : Type*} [MeasurableSpace α]

private theorem measurable_mark (b : Bool) : Measurable (fun x : α => (x, b)) :=
  measurable_id.prodMk measurable_const

/-- Every row consists of a codeword and its acceptance mark. -/
noncomputable def markedLaw (proposal accepted : Measure α) : Measure (α × Bool) :=
  (proposal - accepted).map (fun x => (x, false)) + accepted.map (fun x => (x, true))

theorem markedLaw_true (proposal accepted : Measure α) {s : Set α} (hs : MeasurableSet s) :
    markedLaw proposal accepted (s ×ˢ {true}) = accepted s := by
  rw [markedLaw, add_apply,
    Measure.map_apply (measurable_mark false) (hs.prod (measurableSet_singleton _)),
    Measure.map_apply (measurable_mark true) (hs.prod (measurableSet_singleton _))]
  simp

theorem markedLaw_false (proposal accepted : Measure α) {s : Set α} (hs : MeasurableSet s) :
    markedLaw proposal accepted (s ×ˢ {false}) = (proposal - accepted) s := by
  rw [markedLaw, add_apply,
    Measure.map_apply (measurable_mark false) (hs.prod (measurableSet_singleton _)),
    Measure.map_apply (measurable_mark true) (hs.prod (measurableSet_singleton _))]
  simp

theorem markedLaw_map_fst {proposal accepted : Measure α} [IsFiniteMeasure accepted]
    (hle : accepted ≤ proposal) : (markedLaw proposal accepted).map Prod.fst = proposal := by
  rw [markedLaw, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst (measurable_mark false),
    Measure.map_map measurable_fst (measurable_mark true)]
  change (proposal - accepted).map id + accepted.map id = proposal
  rw [Measure.map_id, Measure.map_id, Measure.sub_add_cancel_of_le hle]

theorem markedLaw_isProbabilityMeasure {proposal accepted : Measure α}
    [IsProbabilityMeasure proposal] [IsFiniteMeasure accepted] (hle : accepted ≤ proposal) :
    IsProbabilityMeasure (markedLaw proposal accepted) := by
  constructor
  have h := Measure.map_apply (μ := markedLaw proposal accepted) (f := Prod.fst)
    measurable_fst MeasurableSet.univ
  rw [markedLaw_map_fst hle, measure_univ, preimage_univ] at h
  exact h.symm

variable (row : Measure (α × Bool)) [IsProbabilityMeasure row]

/-- The first success has the exact accepted submeasure, multiplied by the probability of
the required rejected prefix. -/
theorem firstAccepted_measure_eq {n : ℕ} (i : Fin n) (s : Set α) :
    (Measure.pi fun _ : Fin n => row)
      {book | firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s} =
    row (univ ×ˢ {false}) ^ (i : ℕ) * row (s ×ˢ {true}) := by
  classical
  let box : Fin n → Set (α × Bool) := fun j =>
    if j = i then s ×ˢ {true} else if j < i then univ ×ˢ {false} else univ
  have hbox : {book : Fin n → α × Bool |
        firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s} = univ.pi box := by
    ext book
    simp only [mem_ofPred_eq, firstAccepted_eq_some_iff, mem_pi, mem_univ, true_implies]
    constructor
    · rintro ⟨⟨hi, hprior⟩, hs⟩ j
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [box, hj.ne, hj, hprior j hj]
      · simp [box, hs, hi]
      · simp [box, hj.ne', hj.not_gt]
    · intro h
      have hi : (book i).1 ∈ s ∧ (book i).2 = true := by simpa [box] using h i
      refine ⟨⟨hi.2, fun j hj => ?_⟩, hi.1⟩
      simpa [box, hj, hj.ne] using h j
  rw [hbox, Measure.pi_pi]
  have hmeasure (j : Fin n) : row (box j) =
      if j = i then row (s ×ˢ {true}) else if j < i then row (univ ×ˢ {false}) else 1 := by
    by_cases hji : j = i
    · simp [box, hji]
    · by_cases hlt : j < i <;> simp [box, hji, hlt]
  simp_rw [hmeasure]
  rw [Finset.prod_ite, Finset.prod_ite]
  have hiSingleton : (Finset.univ.filter fun j : Fin n => j = i) = {i} := by
    ext; simp
  have hprefix : ((Finset.univ.filter fun j : Fin n => j ≠ i).filter fun j => j < i) =
      Finset.Iio i := by
    ext j
    simp [and_iff_right_of_imp fun h : j < i => h.ne]
  simp [hiSingleton, hprefix, Fin.card_Iio, mul_comm]

/-- All proposals must fail for the scan to return no label. -/
theorem firstAccepted_none_measure (n : ℕ) :
    (Measure.pi fun _ : Fin n => row)
      {book | firstAccepted (fun j => (book j).2) = none} =
    row (univ ×ˢ {false}) ^ n := by
  have hbox : {book : Fin n → α × Bool | firstAccepted (fun j => (book j).2) = none} =
      univ.pi fun _ : Fin n => univ ×ˢ {false} := by
    ext book
    simp [firstAccepted_eq_none_iff, mem_pi]
  rw [hbox, Measure.pi_pi]
  simp

/-- Sum over the disjoint events in which each individual proposal is selected. -/
theorem firstAccepted_success_measure (n : ℕ) {s : Set α} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n => row)
      {book | ∃ i, firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s} =
    (∑ i : Fin n, row (univ ×ˢ {false}) ^ (i : ℕ)) * row (s ×ˢ {true}) := by
  let slice (i : Fin n) : Set (Fin n → α × Bool) :=
    {book | firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s}
  have hd : Pairwise (Disjoint on slice) := by
    intro i j hij
    refine disjoint_left.mpr fun book hi hj => ?_
    exact hij (Option.some.inj (hi.1.symm.trans hj.1))
  have hm (i : Fin n) : MeasurableSet (slice i) :=
    (measurableSet_firstAccepted_eq (fun j => measurable_snd.comp (measurable_pi_apply j))
      (some i)).inter ((measurable_fst.comp (measurable_pi_apply i)) hs)
  have he : {book : Fin n → α × Bool |
        ∃ i, firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s} = ⋃ i, slice i := by
    ext book
    simp [slice]
  rw [he, measure_iUnion hd hm, tsum_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => firstAccepted_measure_eq row i s

theorem rejected_mass_eq (row : Measure (α × Bool)) [IsProbabilityMeasure row] :
    row (univ ×ˢ {false}) = 1 - row (univ ×ˢ {true}) := by
  have he : (univ ×ˢ ({true} : Set Bool))ᶜ = (univ : Set α) ×ˢ {false} := by
    ext x
    rcases x with ⟨x, b⟩
    cases b <;> simp
  rw [← he, measure_compl (MeasurableSet.univ.prod (measurableSet_singleton _)) (measure_ne_top _ _),
    measure_univ]

/-- On success, the mass of a test event is at most its ideal value plus the target mass
outside the clipping region. The cover-failure probability can be added separately. -/
theorem firstAccepted_success_upper (n : ℕ) {target : Measure α} [IsProbabilityMeasure target]
    {g : Set α} (hg : MeasurableSet g) (c : ℝ≥0∞)
    (hrow : ∀ s, MeasurableSet s → row (s ×ˢ {true}) = c * target (s ∩ g))
    {s : Set α} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n => row)
      {book | ∃ i, firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s} ≤
    target s + target gᶜ := by
  let success (s : Set α) := (Measure.pi fun _ : Fin n => row)
    {book | ∃ i, firstAccepted (fun j => (book j).2) = some i ∧ (book i).1 ∈ s}
  let weight := (∑ i : Fin n, row (univ ×ˢ {false}) ^ (i : ℕ)) * c
  have hsuccess (s : Set α) (hs : MeasurableSet s) : success s = weight * target (s ∩ g) := by
    dsimp only [success, weight]
    rw [firstAccepted_success_measure row n hs, hrow s hs, mul_assoc]
  have huniv : success univ = weight * target g := by
    simpa using hsuccess univ MeasurableSet.univ
  have hprob (s : Set α) : success s ≤ 1 := prob_le_one
  have hpart : target g + target gᶜ = 1 := by
    rw [measure_add_measure_compl hg, measure_univ]
  change success s ≤ _
  calc
    success s = success s * (target g + target gᶜ) := by rw [hpart, mul_one]
    _ = success univ * target (s ∩ g) + success s * target gᶜ := by
      rw [mul_add, huniv, hsuccess s hs, mul_right_comm weight (target (s ∩ g)) (target g)]
    _ ≤ 1 * target s + 1 * target gᶜ := add_le_add
      (mul_le_mul' (hprob univ) (measure_mono inter_subset_left))
      (mul_le_mul' (hprob s) le_rfl)
    _ = target s + target gᶜ := by simp

section Trajectory

variable {ι : Type*} {labels : ι → ℕ} {Table : ι → Type*}

/-- At each block, access the input and compression tables at the previous true labels. -/
def trajectory (step : ℕ → (∀ i, Fin (labels i)) → (∀ i, Table i) → ∀ i, Fin (labels i))
    (book : ℕ → ∀ i, Fin (labels i) → Table i) (initial : ∀ i, Fin (labels i)) :
    ℕ → ∀ i, Fin (labels i)
  | 0 => initial
  | b + 1 =>
    let previous := trajectory step book initial b
    step b previous (fun i => book b i (previous i))

/-- Resampling tables that the true path never visits preserves that path. -/
theorem trajectory_agree {step : ℕ → (∀ i, Fin (labels i)) →
      (∀ i, Table i) → ∀ i, Fin (labels i)}
    {book book' : ℕ → ∀ i, Fin (labels i) → Table i} {initial : ∀ i, Fin (labels i)}
    (b : ℕ)
    (hbook : ∀ k < b, ∀ i, book k i (trajectory step book initial k i) =
      book' k i (trajectory step book initial k i)) :
    trajectory step book initial b = trajectory step book' initial b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hprevious := ih fun k hk => hbook k (Nat.lt_succ_of_lt hk)
    have hrows : (fun i => book b i (trajectory step book initial b i)) =
        fun i => book' b i (trajectory step book initial b i) :=
      funext (hbook b (Nat.lt_succ_self _))
    simp only [trajectory]
    rw [hrows, hprevious]

end Trajectory

end Networks.NoisyCover
