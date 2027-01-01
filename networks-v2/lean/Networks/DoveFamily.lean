import Networks.Dove

/-! Families of named projection assignments and simultaneous measurements.
The index type need not be finite. Only the names and the answer types of
the measurements will have to be finite. -/

namespace Networks.Dove

noncomputable section

structure Family (V I : Type) (n : I → ℕ) where
  X : ∀ i, V → Mat (n i)
  proj : ∀ i v, Projection (X i v)

structure Joint (Ω : Type) [Fintype Ω] (d : ℕ) where
  Y : Ω → Mat d
  proj : ∀ o, Projection (Y o)
  sum : ∑ o, Y o = 1
  orth : ∀ a b, a ≠ b → Y a * Y b = 0

def Reads {Ω : Type} [Fintype Ω] {d : ℕ} (J : Joint Ω d) (X : Mat d) (bit : Ω → Bool) : Prop :=
  ∀ o, X * J.Y o = if bit o then J.Y o else 0

end
end Networks.Dove
