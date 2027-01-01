import Networks.HeatInterface

/-! Receiver neighborhoods for the draft channel. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Letters.Channel MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V]

@[simp] theorem mem_senders {E : Finset (V × V)} {i : V} {j : V × Bool} :
    j ∈ senders E i ↔ j.1 = i ∨ (j.1, i) ∈ E := by
  simp [senders, neighborhood]

/-- The nonzero gains into a receiver only involve words in its neighborhood. -/
theorem draftGain_eq_zero_of_notMem_senders {E : Finset (V × V)} (l : Links)
    (p : V → DraftPower) {i j : V × Bool} (hj : j ∉ senders E i.1) :
    (draftChannel (incoming E) l p).gain i j = 0 := by
  have hne : i.1 ≠ j.1 := fun h => hj (mem_senders.mpr (Or.inl h.symm))
  have hnot : j.1 ∉ incoming E i.1 := fun h => hj (mem_senders.mpr (Or.inr (mem_incoming.mp h)))
  change draftGain (incoming E) l p i j = 0
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp [draftGain, hne, hnot]

variable {n : ℕ}

/-- The noiseless part of the receiver's observation, as a function of its neighborhood. -/
def restrictedSignal (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (i : V × Bool) (x : senders E i.1 → Space n) : Space n :=
  ∑ j : senders E i.1, ((draftChannel (incoming E) l p).gain i j : ℝ) • x j

theorem signal_eq_restrict (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (i : V × Bool) (x : V × Bool → Space n) :
    (draftChannel (incoming E) l p).signal x i = restrictedSignal E l p i (fun j => x j) := by
  let gain := (draftChannel (incoming E) l p).gain
  change (∑ j, (gain i j : ℝ) • x j) = ∑ j : senders E i.1, (gain i j : ℝ) • x j
  refine Eq.trans ?_ (Finset.sum_attach (senders E i.1) (fun j => (gain i j : ℝ) • x j)).symm
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  change ((draftChannel (incoming E) l p).gain i j : ℝ) • x j = 0
  rw [draftGain_eq_zero_of_notMem_senders l p hj, Rat.cast_zero, zero_smul]

theorem measurable_restrictedSignal (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (i : V × Bool) : Measurable (restrictedSignal (n := n) E l p i) := by
  unfold restrictedSignal
  fun_prop

/-- Finite second moments of the local words imply a finite signal second moment. -/
theorem integrable_sq_restrictedSignal (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (i : V × Bool) (Q : Measure (senders E i.1 → Space n))
    (hQ : ∀ j, Integrable (fun z => ‖z j‖ ^ 2) Q) :
    Integrable (fun z => ‖restrictedSignal E l p i z‖ ^ 2) Q := by
  let a := fun (j : senders E i.1) (z : senders E i.1 → Space n) =>
    ((draftChannel (incoming E) l p).gain i j : ℝ) • z j
  have ha (j : senders E i.1) : MemLp (a j) 2 Q :=
    ((memLp_two_iff_integrable_sq_norm (measurable_pi_apply j).aestronglyMeasurable).mpr
      (hQ j)).const_smul ((draftChannel (incoming E) l p).gain i j : ℝ)
  have hs : MemLp (restrictedSignal E l p i) 2 Q :=
    memLp_finsetSum (f := a) Finset.univ (fun j _ => ha j)
  exact (memLp_two_iff_integrable_sq_norm
    (measurable_restrictedSignal E l p i).aestronglyMeasurable).mp hs

end Networks.Heat
