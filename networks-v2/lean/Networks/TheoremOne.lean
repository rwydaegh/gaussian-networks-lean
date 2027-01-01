import Networks.ProofAssembly
import Networks.HeatComparison

/-! The range and degree classifications for relay networks, and the scalar
interference corollary. Capacities without a unit conversion are in nats. -/

namespace Networks.Manuscript
open Networks.Range
open scoped Computability

theorem capacity_range : RangeTheorem :=
  (classifications Heat.comparison matrix_instance).1

theorem fixed_graph :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k), ∀ u : ℝ, UnitScale u →
      ∀ x : ℝ, 0 ≤ x → LeftCE x →
        ∃ H : FullRelayChannel (ExactNode k), H.direct = 0 ∧
          (w.atRate x).Fits H.toRelayChannel ∧
          H.capacity / u = x ∧ H.averageCapacity / u = x ∧
          H.toRelayChannel.maximalCapacity / u = x :=
  capacity_range.1

theorem relay_values (u : ℝ) (hu : UnitScale u) (x : ℝ) :
    (∃ (ι : Type) (_ : Fintype ι) (H : FullRelayChannel ι), H.averageCapacity / u = x) ↔
      0 ≤ x ∧ LeftCE x :=
  capacity_range.2.1 u hu x

theorem relay_degrees (u : ℝ) (hu : UnitScale u) (g : ℕ →. ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (H : FullRelayChannel ι),
      HasRealDegree (H.averageCapacity / u) g) ↔
      ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g :=
  capacity_range.2.2 u hu g

theorem halting_capacity :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k),
      ∃ H : FullRelayChannel (ExactNode k), H.direct = 0 ∧ w.Fits H.toRelayChannel ∧
      H.capacity / Real.log 2 = digitSum quarterWeights Halts ∧
      H.averageCapacity / Real.log 2 = digitSum quarterWeights Halts ∧
      ¬ IsComputableReal (H.averageCapacity / Real.log 2) ∧
      HasRealDegree (H.capacity / Real.log 2) (setOracle Halts) ∧
      HasRealDegree (H.averageCapacity / Real.log 2) (setOracle Halts) :=
  capacity_range.1.halting

theorem scalar_range : ScalarRange :=
  (classifications Heat.comparison matrix_instance).2

theorem scalar_values :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, UnitScale u → ∀ A : ℝ,
      (0 ≤ A ∧ LeftCE A) ↔ ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧
        H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A :=
  scalar_range.2

theorem scalar_degrees :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, UnitScale u → ∀ g : ℕ →. ℕ,
      (∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g) ↔
      ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧ H.sumCapacity = H.averageSumCapacity ∧
        HasRealDegree (H.sumCapacity / u) g :=
  ICSum.fixed_users_degrees Heat.comparison (packed_of_matrix matrix_instance)

end Networks.Manuscript

#print axioms Networks.Manuscript.capacity_range
#print axioms Networks.Manuscript.fixed_graph
#print axioms Networks.Manuscript.relay_values
#print axioms Networks.Manuscript.relay_degrees
#print axioms Networks.Manuscript.halting_capacity
#print axioms Networks.Manuscript.scalar_range
#print axioms Networks.Manuscript.scalar_values
#print axioms Networks.Manuscript.scalar_degrees
