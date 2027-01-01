import Networks.EnumDense
import Networks.EnumWitnessRate
import Networks.CutSource

/-!
The supremum of certified rates, with zero adjoined, is the operational
capacity. A certificate records only boxes on which decoding succeeds.
The bound on the error probability can exceed the actual error.
-/
noncomputable section
namespace Networks

variable {ι : Type} [Fintype ι]

namespace FullRelayChannel

theorem capacity_isLUB (H : FullRelayChannel ι) :
    IsLUB {R | H.achievable R} H.capacity := by
  refine isLUB_csSup ⟨0, H.zero_achievable⟩ ?_
  simpa only [H.averageAchievable_eq_achievable] using H.averageAchievable_bddAbove

theorem averageCapacity_isLUB (H : FullRelayChannel ι) :
    IsLUB {R | H.averageAchievable R} H.averageCapacity := by
  rw [H.averageCapacity_eq_capacity, H.averageAchievable_eq_achievable]
  exact H.capacity_isLUB

theorem capacity_nonneg (H : FullRelayChannel ι) : 0 ≤ H.capacity :=
  H.capacity_isLUB.1 H.zero_achievable

theorem capacity_bits_nonneg (H : FullRelayChannel ι) : 0 ≤ H.capacity / Real.log 2 :=
  div_nonneg H.capacity_nonneg (Real.log_nonneg (by norm_num))

end FullRelayChannel

namespace Enum

open Capacity

variable {n m N : ℕ} {p : Fin N → Path ι n} {H : FullRelayChannel ι}

theorem certificate_bound (v : Valid H m p) {t : ℝ} (ht : 1 - t < mass m p) :
    certRate m n t ≤ H.capacity / Real.log 2 := by
  rcases le_total (certRate m n t) 0 with hz | hz
  · exact hz.trans H.capacity_bits_nonneg
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (H.capacity_isLUB.1 (achievable_of_valid v (t := t) (by linarith) hz le_rfl))

theorem certificates_dense {y : ℝ} (hy : 0 ≤ y) (hyC : y < H.capacity / Real.log 2) :
    ∃ (m n N : ℕ) (p : Fin N → Path ι n) (t : QCode),
      Valid H m p ∧ 1 - (t.val : ℝ) < mass m p ∧ y < certRate m n t.val := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R, hR, hlt⟩ := (lt_isLUB_iff H.capacity_isLUB).mp ((lt_div_iff₀ hlog).mp hyC)
  obtain ⟨n,_,c,hp,t,he,hr⟩ := dense_rate H hR hy ((lt_div_iff₀ hlog).mpr hlt)
  obtain ⟨N,p,v,hm⟩ := valid_of_error_lt hp he
  exact ⟨Fintype.card c.M,n,N,p,t,v,hm,hr⟩

/-- This lower cut description quantifies over finite rational data and
strict tests. The particular Hamming bound need not be sharp at fixed n. -/
theorem lt_capacity_iff_certificate {y : ℝ} (hy : 0 ≤ y) :
    y < H.capacity / Real.log 2 ↔
    ∃ (m n N : ℕ) (p : Fin N → Path ι n) (t : QCode),
      Valid H m p ∧ 1 - (t.val : ℝ) < mass m p ∧ y < certRate m n t.val := by
  refine ⟨certificates_dense hy, ?_⟩
  rintro ⟨_,_,_,_,_,v,ht,hy⟩
  exact hy.trans_le (certificate_bound v ht)

end Enum
end Networks

#print axioms Networks.Enum.lt_capacity_iff_certificate
