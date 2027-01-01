import Networks.ICSumTable

/-! Rational endpoints for a prescribed trace of the decoder comparisons. -/

namespace Networks.ICSum

variable {n : ℕ}

/-- A false comparison imposes a closed lower bound on the noise coordinate. -/
def lower (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ) (t : ℕ)
    (i : Fin n) : ℚ :=
  (l.zip bits).foldr (fun p acc =>
    if p.1.1 = i ∧ p.2 = false then max (p.1.2 - shift i) acc else acc) (-(t : ℚ))

/-- A true comparison imposes an open upper bound on the noise coordinate. -/
def upper (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ) (t : ℕ)
    (i : Fin n) : ℚ :=
  (l.zip bits).foldr (fun p acc =>
    if p.1.1 = i ∧ p.2 = true then min (p.1.2 - shift i) acc else acc) (t : ℚ)

end Networks.ICSum
