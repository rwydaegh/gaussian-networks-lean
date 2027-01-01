import Networks.NoisyPathRates

/-! Simultaneous rate margins for every cut of a finite relay network. -/

noncomputable section

namespace Networks.NoisyPath

open Finset

/-- The strict cut inequalities leave one positive margin that works for
every cut. The means of the local likelihood scores are `c i` for covering
and `p S` for packing. -/
theorem exists_rates_of_cut_strict {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (p : Finset ι → ℝ) (hc : ∀ i, 0 ≤ c i) {R : ℝ}
    (hR : ∀ S, R < p S - ∑ i ∈ S, c i) :
    ∃ (δ : ℝ) (r : ι → ℝ) (q : Finset ι → ℝ),
      0 < δ ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, c i < r i) ∧
      (∀ S, R + δ + ∑ i ∈ S, r i ≤ q S) ∧ (∀ S, q S < p S) := by
  let f (S : Finset ι) := p S - ∑ i ∈ S, c i
  obtain ⟨S, _, hS⟩ := Finset.exists_min_image (Finset.univ : Finset (Finset ι)) f
    ⟨∅, Finset.mem_univ _⟩
  have hp (U : Finset ι) : f S + ∑ i ∈ U, c i ≤ p U :=
    le_sub_iff_add_le.mp (hS U (Finset.mem_univ U))
  obtain ⟨δ, r, q, _, hδ, hr₀, hr, hq, hp', _⟩ := exists_rates c p hc (hR S) hp
  exact ⟨δ, r, q, hδ, hr₀, hr, hq, hp'⟩

end Networks.NoisyPath
