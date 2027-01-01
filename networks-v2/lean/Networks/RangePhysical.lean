import Networks.RangeRealization
import Networks.PriceGrid

/-! The numerical realization step for the manuscript's one fixed graph. -/
namespace Networks.Range

/-- A single interference support supplies both responses, including the
computable gain searches and all trial-height comparisons. -/
theorem dual_of_packed (heat : Heat.Comparison) (body : Price.PackedBody programBody9) :
    ∃ k : ℕ, 0 < k ∧ ∃ H₀ : ScalarIC (Fin k), DualFamily H₀ := by
  obtain ⟨k,hk,H₀,hp⟩ := Price.priced_grid heat body
  exact ⟨k,hk,H₀,hp.dual⟩

/-- The order of quantifiers fixes the number of relays and the wiring
before the target and the rate unit. For zero only the final cut is off. -/
theorem physical_range (heat : Heat.Comparison) (body : Price.PackedBody programBody9)
    (hrelay : ∀ k : ℕ, 0 < k → RelayInputs k) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k), ∀ u : ℝ, u = 1 ∨ u = Real.log 2 →
      ∀ A : ℝ, 0 ≤ A → LeftCE A →
        ∃ H : RelayChannel (ExactNode k), (w.atRate A).Fits H ∧
          H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A := by
  obtain ⟨k,hk,H₀,hp⟩ := Price.priced_grid heat body
  exact ⟨k,hk,priced_range hp (hrelay k hk)⟩

end Networks.Range

#print axioms Networks.Range.dual_of_packed
#print axioms Networks.Range.physical_range

