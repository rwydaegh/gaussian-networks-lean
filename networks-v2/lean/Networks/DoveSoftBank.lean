import Networks.Dove
import Networks.DoveSpectral
import Networks.DoveTensor
import Networks.DoveSoftBankFactor
import Networks.DoveCutoff

/-! Approximate signed-row gates using a bank of auxiliary magic squares. -/

namespace Networks.Dove

/-- The two spectral questions and the gate commuting with the assembled
diagonal. The gate constraints use squared Frobenius errors. -/
structure SoftBankRow {k d : ℕ} (T : Bits k → Mat d) (j : Fin k) (tol : ℝ) where
  row : SignedRow (Mat d) k
  terms : ∀ u, row.B u = T u
  magic : Fin k → MagicSquare (Mat d)
  selfAdjoint : ∀ i a b, star ((magic i).entry a b) = (magic i).entry a b
  x : ∀ i, row.X.sign i = (magic i).entry 0 1
  z : ∀ i, row.Z.sign i = (magic i).entry 1 0
  gate : Mat d
  gate_proj : Projection gate
  orth : 64 * Capacity.Edge.sqNorm (gate * row.P) ≤ tol
  incl : 64 * Capacity.Edge.sqNorm ((1 - gate) * row.P' j) ≤ tol
  comm : Commute gate row.diagonal

/-- An amplified row admits a commuting gate with tolerance controlled by the
cutoff and the unamplified signed residual. -/
theorem soft_bank_row {k m d n : ℕ} (B : MagicBank m d n) (hk : k ≤ m)
    (T : Bits k → Mat d) (j : Fin k) (hp : ∀ u, Projection (T u))
    (t : ℝ) (ht : 0 < t) (tol : ℝ) (h1 : 256 * t^2 ≤ tol)
    (h2 : 256 * Capacity.Edge.sqNorm (∑ u, signed (u j) (T u)) / t^2 ≤ tol) :
    Nonempty (SoftBankRow (fun u => B.amp (T u)) j tol) := by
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
  have haffine : row.affine j = B.amp (∑ u, signed (u j) (T u)) := by
    simp only [SignedRow.affine, row, map_sum, hmap]
  have hblock : Capacity.Edge.sqNorm (row.P * row.diagonal * row.P' j) ≤
      Capacity.Edge.sqNorm (∑ u, signed (u j) (T u)) := by
    simpa only [haffine, B.sqNorm_amp] using row.pdp'_sqNorm_le_affine j
  have hdiag : Projection row.diagonal := by
    obtain ⟨hs, hi⟩ := row.diagonal_projection
      (fun u => (hproj u).selfAdjoint) (fun u => (hproj u).idempotent)
    exact ⟨hs, hi⟩
  have hP : Projection row.P := ⟨X.outcome_star _, X.outcome_sq _⟩
  have hP' : Projection (row.P' j) := ⟨X.outcome_star _, X.outcome_sq _⟩
  have hneq : zeroBits ≠ flip j zeroBits := by
    intro he
    simpa [zeroBits, flip] using congrFun he j
  have hPP' : row.P * row.P' j = 0 := by
    rw [SignedRow.P, SignedRow.P', row.X.outcome_mul, ite_eq_right hneq]
  obtain ⟨H, hH, hcomm, hincl, horth⟩ :=
    approximate_gate row.diagonal row.P (row.P' j) hdiag hP hP' hPP' t ht
  have hincl' : 64 * Capacity.Edge.sqNorm ((1 - H) * row.P' j) ≤ tol := by
    calc
      _ ≤ 64 * (4 * t^2) := mul_le_mul_of_nonneg_left hincl (by norm_num)
      _ = 256 * t^2 := by ring
      _ ≤ tol := h1
  have horth' : 64 * Capacity.Edge.sqNorm (H * row.P) ≤ tol := by
    calc
      _ ≤ 64 * (4 * Capacity.Edge.sqNorm (row.P * row.diagonal * row.P' j) / t^2) :=
        mul_le_mul_of_nonneg_left horth (by norm_num)
      _ ≤ 64 * (4 * Capacity.Edge.sqNorm (∑ u, signed (u j) (T u)) / t^2) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hblock (by norm_num))
            (sq_nonneg t)) (by norm_num)
      _ = 256 * Capacity.Edge.sqNorm (∑ u, signed (u j) (T u)) / t^2 := by ring
      _ ≤ tol := h2
  exact ⟨{ row := row
           terms := fun _ => rfl
           magic := M
           selfAdjoint := hself
           x := hx
           z := hz'
           gate := H
           gate_proj := hH
           orth := horth'
           incl := hincl'
           comm := hcomm }⟩

#print axioms soft_bank_row

end Networks.Dove
