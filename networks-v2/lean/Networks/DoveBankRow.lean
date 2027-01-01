import Networks.Dove
import Networks.DoveSpectral
import Networks.DoveTensor

/-! Exact signed-row realizations using a bank of auxiliary magic squares. -/

namespace Networks.Dove

/-- The two spectral questions for a signed row, the magic squares that
implement their signs, and the gate certifying that the affine row vanishes. -/
structure BankRow {k d : ℕ} (T : Bits k → Mat d) (j : Fin k) where
  row : SignedRow (Mat d) k
  terms : ∀ u, row.B u = T u
  magic : Fin k → MagicSquare (Mat d)
  selfAdjoint : ∀ i a b, star ((magic i).entry a b) = (magic i).entry a b
  x : ∀ i, row.X.sign i = (magic i).entry 0 1
  z : ∀ i, row.Z.sign i = (magic i).entry 1 0
  gate : Mat d
  gate_proj : Projection gate
  orth : gate * row.P = 0
  incl : gate * row.P' j = row.P' j
  comm : Commute gate row.diagonal

/-- A zero signed row of projections has an exact realization on the
amplified space, using the first `k` squares of the bank as its signs. -/
theorem bank_row {k m d n : ℕ} (B : MagicBank m d n) (hk : k ≤ m)
    (T : Bits k → Mat d) (j : Fin k) (hp : ∀ u, Projection (T u))
    (hz : (∑ u, signed (u j) (T u)) = 0) :
    Nonempty (BankRow (fun u => B.amp (T u)) j) := by
  let idx : Fin k ↪ Fin m := Fin.castLEEmb hk
  let M (i : Fin k) := B.square (idx i)
  let sx (i : Fin k) := (M i).entry 0 1
  let sz (i : Fin k) := (M i).entry 1 0
  have hself (i a b) : star ((M i).entry a b) = (M i).entry a b :=
    B.selfAdjoint (idx i) a b
  have hcross (i l : Fin k) (h : i ≠ l) (a b c e : Fin 3) :
      Commute ((M i).entry a b) ((M l).entry c e) :=
    B.cross (idx i) (idx l) (fun he => h (idx.injective he)) a b c e
  have hsame (a b : Fin 3) (i l : Fin k) :
      Commute ((M i).entry a b) ((M l).entry a b) := by
    by_cases h : i = l
    · subst l
      exact Commute.refl _
    · exact hcross i l h a b a b
  obtain ⟨X, hx⟩ := exists_signed_context sx (fun i => hself i 0 1)
    (fun i => (M i).square 0 1) (hsame 0 1)
  obtain ⟨Z, hz'⟩ := exists_signed_context sz (fun i => hself i 1 0)
    (fun i => (M i).square 1 0) (hsame 1 0)
  let row : SignedRow (Mat n) k :=
    { X := X
      Z := Z
      B := fun u => B.amp (T u)
      cross := by
        intro i l
        rw [hx, hz']
        by_cases h : i = l
        · subst l
          simpa [signed, sx, sz] using (M i).anticommute
        · simpa [signed, h, sx, sz] using (hcross i l h 0 1 1 0).eq
      X_B := fun i u => by
        rw [hx]
        exact B.commutes (idx i) 0 1 (T u)
      Z_B := fun i u => by
        rw [hz']
        exact B.commutes (idx i) 1 0 (T u) }
  have hproj (u : Bits k) : Projection (row.B u) := by
    change Projection (B.amp (T u))
    constructor
    · rw [← map_star, (hp u).selfAdjoint]
    · rw [← map_mul, (hp u).idempotent]
  have hmap (u : Bits k) :
      B.amp (signed (u j) (T u)) = signed (u j) (B.amp (T u)) := by
    cases u j <;> simp [signed]
  have hzero : row.affine j = 0 := by
    have h := congrArg (fun A => B.amp A) hz
    simpa only [SignedRow.affine, row, map_sum, map_zero, hmap] using h
  obtain ⟨H, hH, horth, hincl, hcomm⟩ := row.exists_exact_gate j hproj hzero
  exact ⟨{ row := row
           terms := fun _ => rfl
           magic := M
           selfAdjoint := hself
           x := hx
           z := hz'
           gate := H
           gate_proj := hH
           orth := horth
           incl := hincl
           comm := hcomm }⟩

#print axioms bank_row

end Networks.Dove
