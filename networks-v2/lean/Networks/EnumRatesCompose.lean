import Networks.EnumRates
import Networks.EnumCompose

/-!
The energy constraint on every trajectory and the constraint in expectation
give exactly the same achievable rates. The proof also covers channels with
a direct source-to-sink link.
-/

noncomputable section

namespace Networks

variable {ι : Type} [Fintype ι]

namespace FullRelayChannel
variable (H : FullRelayChannel ι)

theorem achievable_of_averageAchievable {R : ℝ} (h : H.averageAchievable R) :
    H.achievable R :=
  Enum.peak_of_average H (fun c => Enum.achievable_of_average H c) h

theorem averageAchievable_iff {R : ℝ} : H.averageAchievable R ↔ H.achievable R :=
  ⟨H.achievable_of_averageAchievable, H.averageAchievable_of_achievable⟩

theorem averageAchievable_eq_achievable : H.averageAchievable = H.achievable :=
  funext fun _ => propext H.averageAchievable_iff

theorem averageCapacity_eq_capacity : H.averageCapacity = H.capacity := by
  simp only [averageCapacity, capacity, H.averageAchievable_eq_achievable]

end FullRelayChannel

namespace RelayChannel
variable (H : RelayChannel ι)

theorem achievable_of_averageAchievable {R : ℝ} (h : H.averageAchievable R) :
    H.achievable R := by
  have he := (H.withDirect 0).averageAchievable_iff (R := R)
  rw [H.withDirect_zero_averageAchievable, H.withDirect_zero_achievable] at he
  exact he.mp h

theorem averageAchievable_iff {R : ℝ} : H.averageAchievable R ↔ H.achievable R :=
  ⟨H.achievable_of_averageAchievable, H.averageAchievable_of_achievable⟩

theorem averageAchievable_eq_achievable : H.averageAchievable = H.achievable :=
  funext fun _ => propext H.averageAchievable_iff

theorem averageCapacity_eq_capacity : H.averageCapacity = H.capacity := by
  simp only [averageCapacity, capacity, H.averageAchievable_eq_achievable]

end RelayChannel

namespace Enum

/-- A nonnegative rate in bits at or below a certified rate gives an
operationally achievable rate after conversion to nats. -/
theorem achievable_of_le_certRate {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)
    {t y : ℝ} (hc : H.average c) (ht : H.error c < t) (hy : 0 ≤ y)
    (hy' : y ≤ certRate (Fintype.card c.M) n t) : H.achievable (y * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply achievable_of_average H c hc ht (mul_nonneg hy hlog.le)
  exact (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp ((le_div_iff₀ hlog).mp hy')

/-- Strict comparison suffices for the search through rational lower bounds. -/
theorem achievable_of_lt_certRate {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)
    {t y : ℝ} (hc : H.average c) (ht : H.error c < t) (hy : 0 ≤ y)
    (hy' : y < certRate (Fintype.card c.M) n t) : H.achievable (y * Real.log 2) :=
  achievable_of_le_certRate H c hc ht hy hy'.le

end Enum
end Networks

#print axioms Networks.FullRelayChannel.achievable_of_averageAchievable
#print axioms Networks.FullRelayChannel.averageCapacity_eq_capacity
#print axioms Networks.RelayChannel.averageCapacity_eq_capacity
#print axioms Networks.Enum.dense_rate
#print axioms Networks.Enum.achievable_of_le_certRate
