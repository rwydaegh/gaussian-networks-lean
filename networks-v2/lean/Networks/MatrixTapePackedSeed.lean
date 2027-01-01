import Networks.MatrixTapePackedBits
import Networks.MatrixCyclic

/-! Exact packed seed rows and scalar pins. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock Networks.MatrixSeed Networks.MatrixPrintWords Networks.MatrixPrinted
open scoped Matrix

variable {m a b : ℕ}

structure PackedSeed (s : ListOfRows m) (x : Fin m → Bool) (a : ℕ) where
  E : Mat a
  D : Mat a
  J : Mat a
  projectionE : Capacity.Edge.IsProjection E
  projectionD : Capacity.Edge.IsProjection D
  unitaryJ : Jᵀ * J = 1
  cover : (∑ i : Fin s.L, J ^ i.val * E * Jᵀ ^ i.val) = 1
  decodeE : ∀ i : Fin s.L, E * decoded D J i.val = decoded D J i.val * E
  rows : ∀ row ∈ s.rows, eval (fun i => decoded D J i.val) row * E = 0
  pins : ∀ i : Fin m, (decoded D J i.val - (if x i then 1 else 0)) * E = 0

private theorem word_embed {ι : Type*} {V : Matrix (Fin a) (Fin b) ℝ}
    {Y : ι → Mat a} {P : ι → Mat b} (h : ∀ i, Y i * V = V * P i) (ls : List ι) :
    word Y ls * V = V * word P ls := by
  induction ls with
  | nil => simp [word]
  | cons i ls ih =>
    rw [word, word, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private theorem eval_embed {ι : Type*} {V : Matrix (Fin a) (Fin b) ℝ}
    {Y : ι → Mat a} {P : ι → Mat b} (h : ∀ i, Y i * V = V * P i)
    (terms : List (Bool × List ι)) : eval Y terms * V = V * eval P terms := by
  induction terms with
  | nil => simp [eval]
  | cons term terms ih =>
    obtain ⟨neg, ls⟩ := term
    cases neg <;> simp [eval, signed, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, word_embed h, ih]

/-- Every solution of the seed list provides the corresponding packed letters. -/
theorem pack_seed (s : ListOfRows m) (x : Fin m → Bool) (P : Fin s.L → Mat b)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i))
    (hrows : ∀ row ∈ s.rows, eval P row = 0)
    (hpins : ∀ i, P (Fin.castLE s.slots i) = if x i then 1 else 0) :
    Nonempty (PackedSeed s x (s.L*b)) := by
  obtain ⟨E,D,J,V,hE,hD,hJ,_,hEV,hcover,hdecode⟩ := Networks.MatrixCyclic.clocks_pack_fin s.pos P hP
  rw [conjTranspose_eq_transpose_of_trivial] at hJ
  have hneg (i : ℕ) : J ^ (-(i : ℤ)) = Jᵀ ^ i := by
    rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', Matrix.inv_eq_left_inv hJ]
  have hc : (∑ i : Fin s.L, J ^ i.val * E * Jᵀ ^ i.val) = 1 := by
    simpa only [hneg] using hcover
  have hd (i : Fin s.L) :
      E * decoded D J i.val = decoded D J i.val * E ∧ decoded D J i.val * V = V * P i := by
    have hh := hdecode i
    dsimp only at hh
    rw [hneg] at hh
    exact ⟨hh.1, hh.2.1⟩
  refine ⟨⟨E,D,J,hE,hD,hJ,hc,fun i => (hd i).1,?_,?_⟩⟩
  · intro row hrow
    rw [← hEV, ← Matrix.mul_assoc, eval_embed (fun i => (hd i).2), hrows row hrow, Matrix.mul_zero, Matrix.zero_mul]
  · intro i
    let j : Fin s.L := Fin.castLE s.slots i
    have he := (hd j).2
    rw [hpins i] at he
    change decoded D J i.val * V = _ at he
    rw [← hEV, ← Matrix.mul_assoc, Matrix.sub_mul, he]
    cases x i <;> simp

/-- Replicate a perfect seed solution by an arbitrary workspace factor before packing. -/
theorem pack_seed_amplify (s : ListOfRows m) (x : Fin m → Bool) (P : Fin s.L → Mat b)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i))
    (hrows : ∀ row ∈ s.rows, eval P row = 0)
    (hpins : ∀ i, P (Fin.castLE s.slots i) = if x i then 1 else 0) (r : ℕ) :
    Nonempty (PackedSeed s x (s.L*(b*r))) := by
  apply pack_seed s x (fun i => lift b r (P i)) (fun i => lift_projection (T := r) (hP i))
  · intro row hr
    rw [lift_eval, hrows row hr, map_zero]
  · intro i
    rw [hpins i]
    cases x i <;> simp

/-- Select a positive finite seed workspace from perfection. -/
theorem pack_seed_perfect (s : ListOfRows m) (x : Fin m → Bool) (h : s.Perfect x) (r : ℕ) :
    ∃ b, 0 < b ∧ Nonempty (PackedSeed s x (s.L*(b*r))) := by
  obtain ⟨b,hb,P,hP,hr,hpin⟩ := h
  exact ⟨b,hb,pack_seed_amplify s x P hP hr hpin r⟩

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.pack_seed_perfect
