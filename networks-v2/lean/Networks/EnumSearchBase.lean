import Networks.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The bit rate of a single-message certificate and the corresponding sum rate
in nats for k users. In both formulas the denominator is stored minus one.
-/
noncomputable section

namespace Networks.Enum

def certRate (m n : ℕ) (t : ℝ) : ℝ :=
  ((1 - 2*t) * Real.log m - Real.log 2) / ((n : ℝ) + 1) / Real.log 2

def certSumRate (k m n : ℕ) (t : ℝ) : ℝ :=
  ((1 - 2*t) * Real.log m - (k : ℝ) * Real.log 2) / ((n : ℝ) + 1)

theorem certRate_eq (m n : ℕ) (t : ℝ) :
    certRate m n t = certSumRate 1 m n t / Real.log 2 := by
  simp [certRate, certSumRate]

end Networks.Enum
