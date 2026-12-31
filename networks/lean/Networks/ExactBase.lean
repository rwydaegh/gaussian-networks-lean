import Mathlib

/-!
Scalar functions in the positive, fixed-wiring relay construction. Rates use
natural logarithms. A dyadic gain is represented by its rational value.
-/

noncomputable section

namespace Networks.Exact

def j (l p : ℝ) : ℝ := Real.log (1 + l ^ 2 * p) / 2

def f (l u p : ℝ) : ℝ := Real.log (1 + l ^ 2 + u ^ 2 + 2*l*u*Real.sqrt (1-p)) / 2

def D (g : ℝ) : ℝ := Real.log (1 + g^2) / 2

def PosDyadic (g : ℚ) : Prop := 0 < g ∧ ∃ a b : ℕ, g = (a : ℚ) / 2^b

end Networks.Exact
