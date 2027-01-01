import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt

namespace Capacity

/-- An odd prime suffices even for a fibre of size one. This keeps the two
signs of each transvection distinct after reduction. -/
theorem plane_size (h : ℕ) (hh : 0 < h) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ h ≤ p^2 + p + 1 ∧ p^2 + p + 1 ≤ 21*h := by
  obtain ⟨p,hp,hlo,hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (max 2 h.sqrt) (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have hs : h.sqrt.succ ≤ p := by omega
    exact (Nat.lt_succ_sqrt' h).le.trans
      ((Nat.pow_le_pow_left hs 2).trans (by omega))
  · have hs := Nat.sqrt_le' h
    have hu := Nat.sqrt_le_self h
    rcases le_total h.sqrt 2 with he | he
    · rw [max_eq_left he] at hhi
      have hp4 : p ≤ 4 := by omega
      have := Nat.pow_le_pow_left hp4 2
      omega
    · rw [max_eq_right he] at hhi
      have := Nat.pow_le_pow_left hhi 2
      nlinarith

end Capacity
