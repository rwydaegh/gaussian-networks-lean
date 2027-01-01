import Networks.SeedRowsGate

/-! Exact witness assignments for the external pins, wires and signed variables. -/

namespace Networks.SeedRows

open Networks.MatrixClock Networks.SeedCircuit
open scoped Matrix

variable {m l N : ℕ}

noncomputable def assign (C : Circuit m) (l : ℕ) (x : Fin m → Bool) (P : ℕ → Mat N)
    (j : Slots m C.n l) : Mat N :=
  if hp : j.val < m then bitMatrix (x ⟨j.val, hp⟩)
  else if hw : j.val < m + C.n then bitMatrix (C.eval x ⟨j.val - m, by omega⟩)
  else if j.val < m + C.n + l then P (j.val - (m + C.n))
  else 0

@[simp] theorem assign_pin (C : Circuit m) (l : ℕ) (x : Fin m → Bool) (P : ℕ → Mat N)
    (i : Fin m) : assign C l x P (pinSlot C.n l i) = bitMatrix (x i) := by
  simp [assign, pinSlot, i.isLt]

@[simp] theorem assign_wire (C : Circuit m) (l : ℕ) (x : Fin m → Bool) (P : ℕ → Mat N)
    (i : Fin C.n) : wireAssignment (assign C l x P) i = bitMatrix (C.eval x i) := by
  have hw : m + i.val < m + C.n := Nat.add_lt_add_left i.isLt m
  have hp : ¬ (m + i.val < m) := by omega
  unfold wireAssignment assign
  simp [wireSlot, hw, hp]

@[simp] theorem assign_sign (C : Circuit m) (x : Fin m → Bool) (P : ℕ → Mat N)
    (i : Fin l) : assign C l x P (signSlot m C.n i) = P i.val := by
  have hs : m + C.n + i.val < m + C.n + l := Nat.add_lt_add_left i.isLt (m + C.n)
  have hw : ¬ (m + C.n + i.val < m + C.n) := by omega
  have hp : ¬ (m + C.n + i.val < m) := by omega
  simp [assign, signSlot, hp, hw, hs]

private theorem bitMatrix_projection (b : Bool) : Capacity.Edge.IsProjection (bitMatrix (N := N) b) := by
  cases b <;> exact ⟨by simp [bitMatrix], by simp [bitMatrix]⟩

theorem assign_projection (C : Circuit m) (l : ℕ) (x : Fin m → Bool) (P : ℕ → Mat N)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i)) (j : Slots m C.n l) :
    Capacity.Edge.IsProjection (assign C l x P j) := by
  unfold assign
  split_ifs
  · exact bitMatrix_projection _
  · exact bitMatrix_projection _
  · exact hP _
  · exact ⟨by simp, by simp⟩

@[simp] theorem defects_assign (C : Circuit m) (x : Fin m → Bool) (P : ℕ → Mat N)
    (row : Candidate C.n l) (t : Fin 4) :
    SeedSigns.defects (signAssignment (assign C l x P)) row.triple t =
      SeedSigns.defects P row.triple t := by
  simp [SeedSigns.defects, Candidate.triple] <;> rfl

end Networks.SeedRows
