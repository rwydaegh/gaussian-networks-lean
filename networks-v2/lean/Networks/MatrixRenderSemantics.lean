import Networks.MatrixRenderAlgebra

/-! The exact algebraic residual represented by each signed spelling. -/

noncomputable section

namespace Networks.MatrixRender

open Matrix MatrixClock MatrixPrinted MatrixPrintWords MatrixSeed
open scoped BigOperators Matrix Matrix.Norms.Frobenius

variable {d k n N : ℕ}

@[simp] theorem eval_signRow (A : Symbol d k → Mat N) (t : Symbol d k) :
    eval A (signRow t) = sign (A t) := by simp [signRow, sign]

theorem eval_bitRowAt (A : Symbol d k → Mat N) (hU : A .Ua = (A .U)ᵀ)
    (ell : ℕ) (r : Fin k) (j : Fin d) :
    eval A (bitRowAt ell r j) = (2 : ℝ) •
      MatrixReadBits.bit 1 (sign (A (.B j r))) (sign (A (.C j r))) (A .U) ell := by
  simp only [bitRowAt, eval_sub, eval_oneRow, eval_mul, eval_signRow, eval_mono, word_replicate,
    hU, MatrixReadBits.bit, MatrixReadBits.shiftedSign, pow_two, mul_assoc, smul_smul]
  norm_num

theorem eval_bitRow (A : Symbol d k → Mat N) (hU : A .Ua = (A .U)ᵀ)
    (i : Fin (d * (k * n))) : eval A (bitRow i) = (2 : ℝ) • bits n A i := by
  obtain ⟨ell, r, j, rfl⟩ := MatrixWord.index_surjective i
  rw [bits_index]
  simpa only [bitRow, MatrixWord.index, Equiv.symm_apply_apply] using eval_bitRowAt A hU ell.val r j

theorem word_slotWord (A : Symbol d k → Mat N) (hJ : A .Ja = (A .J)ᵀ) (i : ℕ) :
    word A (slotWord i) = decoded (A .D) (A .J) i := by
  simp [slotWord, word_append, word_replicate, word, hJ, decoded, mul_assoc]

theorem word_coverWord (A : Symbol d k → Mat N) (hJ : A .Ja = (A .J)ᵀ) (i : ℕ) :
    word A (coverWord i) = A .J ^ i * A .E * (A .J)ᵀ ^ i := by
  simp [coverWord, word_append, word_replicate, word, hJ, mul_assoc]

theorem eval_seedRow {L : ℕ} (A : Symbol d k → Mat N) (hJ : A .Ja = (A .J)ᵀ)
    (p : Row (Fin L)) : eval A (seedRow p) = (eval (fun i => decoded (A .D) (A .J) i.val) p) * A .E := by
  induction p with
  | nil => simp [seedRow, eval]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change eval A ((b, .E :: w.flatMap (fun i => slotWord i.val)) :: seedRow p) = _
    rw [eval, eval, ih, add_mul, word, word_flatMap]
    simp only [word_slotWord A hJ]
    cases b <;> simp [signed]

/-- The factor used to clear the denominator of the residual. -/
def scale {m L t : ℕ} : Check d k m L t → ℝ
  | .idempotence _ | .commute _ _ => 4
  | .symmetry _ | .commuteE _ | .commuteD _ | .commuteJ _ | .pin _ | .digit _ _ => 2
  | _ => 1

theorem scale_ge_one {m L t : ℕ} (c : Check d k m L t) : 1 ≤ scale c := by cases c <;> norm_num [scale]

/-- The unscaled test residual, with explicit adjoints eliminated. -/
def residual (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N) :
    Check d k (d * (k * (n + 1))) s.L s.rows.length → Mat N
  | .inverseU => A .U * (A .U)ᵀ - 1
  | .inverseJ => A .J * (A .J)ᵀ - 1
  | .cover => 1 - ∑ i : Fin s.L, A .J ^ i.val * A .E * (A .J)ᵀ ^ i.val
  | .symmetry i => bits (n+1) A i - (bits (n+1) A i)ᵀ
  | .idempotence i => bits (n+1) A i - bits (n+1) A i * bits (n+1) A i
  | .commute i j => bits (n+1) A i * bits (n+1) A j - bits (n+1) A j * bits (n+1) A i
  | .commuteE i => bits (n+1) A i * A .E - A .E * bits (n+1) A i
  | .commuteD i => bits (n+1) A i * A .D - A .D * bits (n+1) A i
  | .commuteJ i => bits (n+1) A i * A .J - A .J * bits (n+1) A i
  | .decodeE i => A .E * decoded (A .D) (A .J) i.val - decoded (A .D) (A .J) i.val * A .E
  | .seed r => eval (fun i => decoded (A .D) (A .J) i.val) s.rows[r] * A .E
  | .pin i => (decoded (A .D) (A .J) i.val - bits (n+1) A i) * A .E
  | .digit j r => A (.T j r) - bits (n+1) A (MatrixWord.index (Fin.last n) r j)

/-- With the adjoint letters set to their exact values, the signed spelling
is precisely the residual times its positive denominator. -/
theorem eval_spell (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (ha : ∀ l, A (adj l) = (A l)ᵀ) (c : Check d k (d * (k * (n + 1))) s.L s.rows.length) :
    eval A (spell s c) = scale c • residual s A c := by
  have hU : A .Ua = (A .U)ᵀ := ha .U
  have hJ : A .Ja = (A .J)ᵀ := ha .J
  cases c <;> simp only [spell, residual, scale, eval_sub, eval_mono, eval_oneRow, eval_atom,
    eval_comm, eval_mul, eval_twice, eval_transpose A ha, eval_bitRow A hU, eval_seedRow A hJ,
    word_slotWord A hJ, eval_ofFn, word_coverWord A hJ, signed, Bool.false_eq_true, ite_false,
    word, one_mul, one_smul, hU, hJ, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub] <;> norm_num
  simp only [sub_mul, smul_mul_assoc, smul_sub]

end Networks.MatrixRender
