import Networks.EnumStream
import Networks.EnumSearchCut
import Networks.Paper

/-!
The operational premise in the range and degree theorems. This module
also gives lower enumerations for the broader model with a direct link.
-/

namespace Networks

open Capacity
open scoped Computability

variable {ι : Type} [Fintype ι]

namespace Enum

theorem StreamAt.leftCE {γ : Type*} [Primcodable γ] {f : γ × ℕ → QCode}
    {d : γ} {x : ℝ} (h : StreamAt f d x) (hf : Computable f) : LeftCE x :=
  ⟨fun j => f (d,j), hf.comp ((Computable.const d).pair Computable.id), h.1, h.2⟩

/-- The same semidecision procedure works for every input representing
a network, including negative rational queries and exact rational ties. -/
theorem uniform_lower_cut :
    ∃ P : Table.Net × QCode → Prop, REPred P ∧
      ∀ (ι : Type) [Fintype ι] (H : FullRelayChannel ι) (d : Table.Net), Represents d H →
        ∀ q : QCode, P (d,q) ↔ (q.val : ℝ) < H.capacity / Real.log 2 :=
  ⟨belowStream bitBounds, belowStream_re bitBounds_comp, fun _ _ _ _ hd =>
    (bitBounds_spec hd).belowStream_iff⟩

end Enum

namespace FullRelayChannel

theorem capacity_bits_leftCE (H : FullRelayChannel ι) : LeftCE (H.capacity / Real.log 2) :=
  (Enum.bitBounds_spec (Enum.represents_network H)).leftCE Enum.bitBounds_comp

theorem capacity_leftCE (H : FullRelayChannel ι) : LeftCE H.capacity := by
  obtain ⟨_,g,_,hg,h⟩ := Enum.uniform_enumeration
  exact (h ι H _ (Enum.represents_network H)).2.1.leftCE hg

theorem averageCapacity_bits_leftCE (H : FullRelayChannel ι) :
    LeftCE (H.averageCapacity / Real.log 2) := by
  rw [H.averageCapacity_eq_capacity]
  exact H.capacity_bits_leftCE

theorem averageCapacity_leftCE (H : FullRelayChannel ι) : LeftCE H.averageCapacity := by
  rw [H.averageCapacity_eq_capacity]
  exact H.capacity_leftCE

theorem operational_enumeration (H : FullRelayChannel ι) :
    ∃ B : ℝ, IsLUB {R | H.achievable R} B ∧ IsLUB {R | H.averageAchievable R} B ∧
      0 ≤ B ∧ LeftCE B ∧ LeftCE (B / Real.log 2) :=
  ⟨H.capacity, H.capacity_isLUB, by rw [H.averageAchievable_eq_achievable]; exact H.capacity_isLUB,
    H.capacity_nonneg, H.capacity_leftCE, H.capacity_bits_leftCE⟩

end FullRelayChannel

namespace RelayChannel

theorem operational_enumeration (H : RelayChannel ι) :
    ∃ B : ℝ, IsLUB {R | H.achievable R} B ∧ IsLUB {R | H.averageAchievable R} B ∧
      0 ≤ B ∧ LeftCE B ∧ LeftCE (B / Real.log 2) := by
  simpa only [H.withDirect_zero_achievable, H.withDirect_zero_averageAchievable]
    using (H.withDirect 0).operational_enumeration

theorem capacity_bits_leftCE (H : RelayChannel ι) : LeftCE (H.capacity / Real.log 2) := by
  simpa only [H.withDirect_zero_capacity] using (H.withDirect 0).capacity_bits_leftCE

theorem capacity_leftCE (H : RelayChannel ι) : LeftCE H.capacity := by
  simpa only [H.withDirect_zero_capacity] using (H.withDirect 0).capacity_leftCE

theorem averageCapacity_bits_leftCE (H : RelayChannel ι) :
    LeftCE (H.averageCapacity / Real.log 2) := by
  rw [H.averageCapacity_eq_capacity]
  exact H.capacity_bits_leftCE

theorem averageCapacity_leftCE (H : RelayChannel ι) : LeftCE H.averageCapacity := by
  rw [H.averageCapacity_eq_capacity]
  exact H.capacity_leftCE

end RelayChannel

namespace Paper

/-- The lower-enumeration hypothesis used by the original range theorem. -/
theorem operationalEnumeration : OperationalEnumeration := by
  intro ι _ H
  obtain ⟨B,h,_,_,_,hb⟩ := H.operational_enumeration
  exact ⟨B,h,hb⟩

theorem enumerableValues : EnumerableValues := fun _ _ H => H.capacity_bits_leftCE

end Paper
end Networks

#print axioms Networks.Paper.operationalEnumeration
#print axioms Networks.FullRelayChannel.operational_enumeration
#print axioms Networks.Enum.uniform_lower_cut
