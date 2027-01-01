import Networks.NoUniformNetwork
import Networks.EnumOperational

/-! No uniform synthesis when the requested rate is expressed in nats. -/
namespace Networks.NoUniform

open GapAugEncode
open Nat.Partrec (Code)

private theorem upper_nats (d : Network) : (physical d).capacity ≤ upper d := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ((div_le_iff₀ hp).mp (upper_bounds d).1).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

theorem no_uniform_network_nats :
    ¬ ∃ build : ℕ →. Network, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ d ∈ build (Encodable.encode c), (physical d).capacity = x :=
  no_realizer (fun d => (physical d).capacity) upper upper_comp upper_nats

theorem no_uniform_average_network_nats :
    ¬ ∃ build : ℕ →. Network, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ d ∈ build (Encodable.encode c), (physical d).averageCapacity = x :=
  no_realizer (fun d => (physical d).averageCapacity) upper upper_comp
    (fun d => by rw [FullRelayChannel.averageCapacity_eq_capacity]; exact upper_nats d)

end Networks.NoUniform

#print axioms Networks.NoUniform.no_uniform_network_nats
#print axioms Networks.NoUniform.no_uniform_average_network_nats

