import Networks.ExactPairPacking
import Networks.ExactPairLetters

/-!
The private and cloud rates of the exact relay construction. The letter
powers have a strict backoff before the packing experiment, so zeroing
individual over-budget words costs a vanishing fraction of the errors.
-/

noncomputable section

namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters Letters.Channel

/-- At every sufficiently large block length, any two finite independent
uniform indices within the backed-off rates can be sent by peak-limited
X and Y books. The first receiver knows the cloud index. The second
receiver recovers both indices from its independently noisy observation. -/
theorem exact_pair_books {l u p rA rB ε : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : 0 < p) (hp1 : p < 1) (hA : rA < j l p) (hB : rB < f l u p - j l p)
    (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {A B : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B],
        Real.log (Fintype.card A : ℝ) / n ≤ rA →
        Real.log (Fintype.card B : ℝ) / n ≤ rB →
        PairBooks n l u A B ε := by
  obtain ⟨a, b, s, t, d, α, β, c, hAs, hBt, hs, ht, hd, hα, hβ, hJ, hZ, hX, hY⟩ :=
    exact_pair_letters hl hu hp hp1 hA hB
  obtain ⟨N, hN⟩ := finite_pair_books a b hs ht hd he hα hβ hJ hZ hX hY
  refine ⟨N, fun n hn hNn => ?_⟩
  intro A B _ _ _ _ _ _ _ _ ha hb
  exact hN n hn hNn (ha.trans hAs.le) (hb.trans hBt.le)

end Networks.Exact

#print axioms Networks.Exact.exact_pair_books
