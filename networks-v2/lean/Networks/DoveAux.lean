import Networks.DoveBankRow
import Networks.DoveSigns
import Networks.DoveFamily

/-! A finite list of auxiliary names for each signed row. -/

namespace Networks.Dove
noncomputable section

abbrev Aux (k : ℕ) := (Fin k × Fin 3 × Fin 3) ⊕ (Bool × Bits k) ⊕ (Bool × Bool)

namespace BankRow

variable {k d : ℕ} {T : Bits k → Mat d} {j : Fin k} (W : BankRow T j)

def value : Aux k → Mat d
  | .inl (i,a,b) => signProjection ((W.magic i).entry a b)
  | .inr (.inl (false,u)) => W.row.Z.outcome u
  | .inr (.inl (true,u)) => W.row.Z.outcome u * W.row.B u
  | .inr (.inr (false,false)) => W.row.P
  | .inr (.inr (false,true)) => W.row.P' j
  | .inr (.inr (true,false)) => W.row.diagonal
  | .inr (.inr (true,true)) => W.gate

theorem commute_term (u v : Bits k) :
    Commute (W.row.Z.outcome u) (W.row.B v) :=
  W.row.Z.commute_outcome _ (fun i => W.row.Z_B i v) _

theorem products_orthogonal (u v : Bits k) (h : u ≠ v) :
    W.value (.inr (.inl (true,u))) * W.value (.inr (.inl (true,v))) = 0 := by
  change (W.row.Z.outcome u * W.row.B u) * (W.row.Z.outcome v * W.row.B v) = 0
  calc
    _ = (W.row.Z.outcome u * W.row.Z.outcome v) * (W.row.B u * W.row.B v) := by
      simp only [mul_assoc, ← mul_assoc (W.row.B u), (W.commute_term v u).symm.eq]
    _ = 0 := by rw [W.row.Z.outcome_mul, ite_eq_right h, zero_mul]

theorem value_projection (hp : ∀ u, Projection (T u)) (a : Aux k) :
    Projection (W.value a) := by
  have hb (u : Bits k) : Projection (W.row.B u) := W.terms u ▸ hp u
  rcases a with ⟨i,a,b⟩ | (⟨b,u⟩ | ⟨b,c⟩)
  · exact signProjection_proj (W.selfAdjoint i a b) ((W.magic i).square a b)
  · cases b
    · exact ⟨W.row.Z.outcome_star u, W.row.Z.outcome_sq u⟩
    · change Projection (W.row.Z.outcome u * W.row.B u)
      constructor
      · rw [star_mul, W.row.Z.outcome_star, (hb u).selfAdjoint, (W.commute_term u u).eq]
      · rw [mul_assoc, ← mul_assoc (W.row.B u), (W.commute_term u u).symm.eq,
          mul_assoc (W.row.Z.outcome u), (hb u).idempotent, ← mul_assoc, W.row.Z.outcome_sq]
  · cases b <;> cases c
    · exact ⟨W.row.X.outcome_star _, W.row.X.outcome_sq _⟩
    · exact ⟨W.row.X.outcome_star _, W.row.X.outcome_sq _⟩
    · obtain ⟨h₁,h₂⟩ := W.row.diagonal_projection
        (fun u => (hb u).selfAdjoint) (fun u => (hb u).idempotent)
      exact ⟨h₁,h₂⟩
    · exact W.gate_proj

end BankRow

end
end Networks.Dove
