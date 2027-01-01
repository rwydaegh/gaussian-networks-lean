import Networks.EnumSearchUniform
import Networks.RangeBits

/-!
A finite lower certificate contains a readable message count, block length
and rational error bound. Search over all certificates and all rational
bounds on their rates gives a lower name for capacity.
-/

namespace Networks.Enum

open Capacity

variable {α : Type*} [Primcodable α] {valid : α → Bool} {m n : α → ℕ}
    {t : α → QCode} {C : ℝ}

theorem leftCE_of_bits_certificates (k : ℕ)
    (hv : Computable valid) (hm : Computable m) (hn : Computable n) (ht : Computable t)
    (hC : 0 ≤ C)
    (hupper : ∀ a, valid a = true →
      certSumRate k (m a) (n a) (t a).val / Real.log 2 ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid a = true ∧
      y < certSumRate k (m a) (n a) (t a).val / Real.log 2) :
    LeftCE C :=
  leftCE_of_uniform_certificates (0 : ℕ)
    (hv.comp Computable.snd) (Computable.const k) (hm.comp Computable.snd)
    (hn.comp Computable.snd) (ht.comp Computable.snd) hC hupper hdense

/-- Single-message form, in bits per channel use. -/
theorem leftCE_of_certificates
    (hv : Computable valid) (hm : Computable m) (hn : Computable n) (ht : Computable t)
    (hC : 0 ≤ C)
    (hupper : ∀ a, valid a = true → certRate (m a) (n a) (t a).val ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid a = true ∧
      y < certRate (m a) (n a) (t a).val) :
    LeftCE C := by
  simp only [certRate_eq] at hupper hdense
  exact leftCE_of_bits_certificates 1 hv hm hn ht hC hupper hdense

/-- Sum of rates for k users. The input bounds are in nats. The algorithm
first enumerates bits, then multiplies by a lower name of log 2. -/
theorem leftCE_of_sum_certificates (k : ℕ)
    (hv : Computable valid) (hm : Computable m) (hn : Computable n) (ht : Computable t)
    (hC : 0 ≤ C)
    (hupper : ∀ a, valid a = true → certSumRate k (m a) (n a) (t a).val ≤ C)
    (hdense : ∀ y : ℝ, 0 ≤ y → y < C → ∃ a, valid a = true ∧
      y < certSumRate k (m a) (n a) (t a).val) :
    LeftCE C ∧ LeftCE (C / Real.log 2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := div_nonneg hC hp.le
  have hb : LeftCE (C / Real.log 2) := by
    refine leftCE_of_bits_certificates k hv hm hn ht hc
      (fun a ha => div_le_div_of_nonneg_right (hupper a ha) hp.le) ?_
    intro y hy hyC
    obtain ⟨a,ha,hr⟩ := hdense (y * Real.log 2) (mul_nonneg hy hp.le)
      ((lt_div_iff₀ hp).mp hyC)
    exact ⟨a,ha,(lt_div_iff₀ hp).mpr hr⟩
  have hnats := Range.leftCE_mul_nonneg hb (Range.leftCE_of_computable
    IsComputableReal.log_two) hc hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at hnats
  exact ⟨hnats,hb⟩

end Networks.Enum
