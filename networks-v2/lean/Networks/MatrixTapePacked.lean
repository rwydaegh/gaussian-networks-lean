import Networks.MatrixTapePackedSeed

/-! A common tensor factor of bit letters and an independent packed seed. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Matrix Networks.MatrixClock Networks.MatrixSeed Networks.MatrixPrinted Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius

variable {a d k n B : ℕ} [NeZero B]

/-- Bit values in the coordinate order of the seed list. -/
def prefixBits (h : n + 1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (i : Fin (d * (k * (n + 1)))) : Bool :=
  let (l,r,j) := (MatrixWord.indexEquiv d k (n+1)).symm i
  x (Fin.castLE h l) (j,r)

omit [NeZero B] in
@[simp] theorem prefixBits_index (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (l : Fin (n+1)) (r : Fin k) (j : Fin d) :
    prefixBits h x (MatrixWord.index l r j) = x (Fin.castLE h l) (j,r) := by
  simp [prefixBits, MatrixWord.index]

variable {s : ListOfRows (d * (k * (n + 1)))}

/-- Use a common bit factor for B,C,U and independent workspace letters for
the packed seed. The last-digit letters are scalar projections. -/
def packedLetters (h : n + 1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) : Symbol d k → Mat (a * Fintype.card (BitBasis d k B))
  | .B j r => bitLift a (BitBasis d k B) (bitB x j r)
  | .C j r => bitLift a (BitBasis d k B) (bitC j r)
  | .T j r => if x (Fin.castLE h (Fin.last n)) (j,r) then 1 else 0
  | .U => bitLift a (BitBasis d k B) (bitU d k B)
  | .Ua => (bitLift a (BitBasis d k B) (bitU d k B))ᵀ
  | .D => workspaceLift a (BitBasis d k B) P.D
  | .E => workspaceLift a (BitBasis d k B) P.E
  | .J => workspaceLift a (BitBasis d k B) P.J
  | .Ja => (workspaceLift a (BitBasis d k B) P.J)ᵀ

theorem packedLetters_bit (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (i : Fin (d * (k * (n+1)))) :
    bits (n+1) (packedLetters h x P) i = if prefixBits h x i then 1 else 0 := by
  obtain ⟨l,r,j,rfl⟩ := MatrixWord.index_surjective i
  rw [bits_index, prefixBits_index]
  exact lifted_bit x (Fin.castLE h l) j r

theorem packedLetters_proj (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (v : Symbol d k) (hv : Symbol.types v = .projection) :
    Capacity.Edge.IsProjection (packedLetters h x P v) := by
  cases v with
  | B j r => exact mapped_projection bitLift_transpose (bitB_projection x j r)
  | C j r => exact mapped_projection bitLift_transpose (bitC_projection j r)
  | T j r => cases hbit : x (Fin.castLE h (Fin.last n)) (j,r) <;>
      simp [packedLetters, hbit, Capacity.Edge.IsProjection]
  | D => exact mapped_projection workspaceLift_transpose P.projectionD
  | E => exact mapped_projection workspaceLift_transpose P.projectionE
  | _ => cases hv

theorem packedLetters_unitary (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (v : Symbol d k) (hv : Symbol.types v = .unitary) :
    (packedLetters h x P v)ᵀ * packedLetters h x P v = 1 := by
  cases v with
  | U => exact mapped_unitary bitLift_transpose bitU_unitary
  | Ua => simpa only [packedLetters, transpose_transpose] using
      mul_eq_one_comm.mp (mapped_unitary (f := bitLift a (BitBasis d k B)) bitLift_transpose bitU_unitary)
  | J => exact mapped_unitary workspaceLift_transpose P.unitaryJ
  | Ja => simpa only [packedLetters, transpose_transpose] using
      mul_eq_one_comm.mp (mapped_unitary (f := workspaceLift a (BitBasis d k B)) workspaceLift_transpose P.unitaryJ)
  | _ => cases hv

theorem packedLetters_contract (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (v : Symbol d k) : Contraction (packedLetters h x P v) := by
  cases hv : Symbol.types v with
  | projection => exact contraction_projection (packedLetters_proj h x P v hv)
  | unitary =>
    apply (Dove.isContraction_iff_norm_le_one _).mp
    unfold Dove.IsContraction
    rw [packedLetters_unitary h x P v hv, sub_self]
    exact PosSemidef.zero
  | contraction => exfalso; cases v <;> cases hv

private theorem eval_map {b : ℕ} {ι : Type*} (F : Mat a →ₐ[ℝ] Mat b) (X : ι → Mat a)
    (row : List (Bool × List ι)) : eval (fun i => F (X i)) row = F (eval X row) := by
  have hw (ls : List ι) : word (fun i => F (X i)) ls = F (word X ls) := by
    induction ls with
    | nil => simp [word]
    | cons l ls ih => simp [word, ih]
  induction row with
  | nil => simp [eval]
  | cons p row ih =>
    obtain ⟨neg, ls⟩ := p
    cases neg <;> simp [eval, signed, hw, ih]

set_option maxHeartbeats 1500000 in
/-- The common bit letters, packed seed, and scalar last digits solve all
printed equations on this level. -/
theorem packed_level (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) : LevelTests s (packedLetters h x P) 0 := by
  let A := packedLetters h x P
  let F := workspaceLift a (BitBasis d k B)
  have he : A .E = F P.E := rfl
  have hd : A .D = F P.D := rfl
  have hj : A .J = F P.J := rfl
  have hjt : (A .J)ᵀ = F P.Jᵀ := workspaceLift_transpose P.J
  have hdecode (i : ℕ) : decoded (A .D) (A .J) i = F (decoded P.D P.J i) := by
    rw [decoded, hjt, hd, hj]
    simp only [decoded, map_mul, map_pow]
  have hbits (i : Fin (d * (k * (n + 1)))) :
      bits (n+1) A i = if prefixBits h x i then 1 else 0 := packedLetters_bit h x P i
  have hscalar (b : Bool) : F (if b then 1 else 0) = if b then 1 else 0 := by cases b <;> simp
  change LevelTests s A 0
  refine ⟨?_, ?_, fun j r => packedLetters_proj h x P (.T j r) rfl⟩
  · refine {
      nonneg := le_rfl
      claim := packedLetters_proj h x P .E rfl
      data := packedLetters_proj h x P .D rfl
      shift := packedLetters_unitary h x P .J rfl
      contract := ?_, symm := ?_, idem := ?_, comm := ?_, commE := ?_, commD := ?_, commJ := ?_,
      cover := ?_, decodeE := ?_, rows := ?_, pins := ?_ }
    · intro i
      rw [hbits i]
      cases prefixBits h x i
      · exact contraction_projection (by simp [Capacity.Edge.IsProjection])
      · exact contraction_one
    · intro i; rw [hbits i]; cases prefixBits h x i <;> simp
    · intro i; rw [hbits i]; cases prefixBits h x i <;> simp
    · intro i j; rw [hbits i, hbits j]; cases prefixBits h x i <;> cases prefixBits h x j <;> simp
    · intro i; rw [hbits i]; cases prefixBits h x i <;> simp
    · intro i; rw [hbits i]; cases prefixBits h x i <;> simp
    · intro i; rw [hbits i]; cases prefixBits h x i <;> simp
    · have hh := congrArg F P.cover
      simp only [map_sum, map_mul, map_pow, map_one] at hh
      rw [hjt, he, hj, hh, sub_self, norm_zero]
    · intro i
      have hh := congrArg F (P.decodeE i)
      simp only [map_mul] at hh
      rw [he, hdecode, hh, sub_self, norm_zero]
    · intro i
      have hh := congrArg F (P.rows s.rows[i] (List.getElem_mem (by exact i.isLt)))
      rw [map_mul, map_zero, ← eval_map] at hh
      simp only [he, hdecode, hh, norm_zero, le_refl]
    · intro i
      have hh := congrArg F (P.pins i)
      simp only [map_mul, map_sub, hscalar, map_zero] at hh
      rw [he, hdecode, hbits i, hh, norm_zero]
  · intro j r
    rw [hbits _, prefixBits_index]
    simp [A, packedLetters]

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.packed_level
