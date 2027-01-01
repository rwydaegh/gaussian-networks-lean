import Letters.Fano
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A finite outer code for repetitions of a single-message inner code. -/
noncomputable section

namespace Networks.Enum

/-- The outer index is the transmitted word itself. -/
structure OuterBook (M : Type) (B : ℕ) where
  words : Finset (Fin B → M)
  nonempty : words.Nonempty
  decode : (Fin B → M) → ↥words

variable {M : Type} {B : ℕ}

instance OuterBook.nonempty_words (C : OuterBook M B) : Nonempty ↥C.words :=
  ⟨⟨C.nonempty.choose, C.nonempty.choose_spec⟩⟩

theorem OuterBook.measurable_decode [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (C : OuterBook M B) : Measurable C.decode :=
  measurable_of_finite _

open MeasureTheory

theorem uniform_integral_eq_sum [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (f : M → ℝ) :
    (∫ x, f x ∂Letters.Fano.uniform M) = (∑ x, f x) / (Fintype.card M : ℝ) := by
  rw [Letters.Fano.uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Networks.Enum
