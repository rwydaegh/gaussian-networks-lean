import Networks.MatrixRenderAlgebra

/-! Polynomial size bounds for the signed spellings. -/

namespace Networks.MatrixRender

open MatrixPrinted MatrixPrintWords MatrixSeed
open scoped BigOperators

variable {ι : Type*} {d k n : ℕ}

@[simp] theorem length_mono (w : List ι) : (mono w).length = 1 := rfl
@[simp] theorem length_atom (l : ι) : (atom l).length = 1 := rfl
@[simp] theorem length_oneRow : (oneRow : Row ι).length = 1 := rfl
@[simp] theorem length_neg (p : Row ι) : (neg p).length = p.length := by simp [neg]
@[simp] theorem length_sub (p q : Row ι) : (sub p q).length = p.length + q.length := by simp [sub]
@[simp] theorem length_twice (p : Row ι) : (twice p).length = p.length + p.length := by simp [twice]
@[simp] theorem length_transpose (p : Row (Symbol d k)) : (transpose p).length = p.length := by
  simp [transpose]

@[simp] theorem length_mul (p q : Row ι) : (mul p q).length = p.length * q.length := by
  induction p with
  | nil => simp [mul]
  | cons t p ih =>
    simp only [mul, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    change q.length + (mul p q).length = _
    rw [ih, Nat.add_mul, one_mul, add_comm]

@[simp] theorem length_comm (p q : Row ι) : (comm p q).length = p.length * q.length + q.length * p.length := by
  simp [comm]

@[simp] theorem letters_append (p q : Row ι) : letters (p ++ q) = letters p + letters q := by
  simp [letters]

@[simp] theorem letters_mono (w : List ι) : letters (mono w) = w.length := by simp [letters, mono]
@[simp] theorem letters_atom (l : ι) : letters (atom l) = 1 := rfl
@[simp] theorem letters_oneRow : letters (oneRow : Row ι) = 0 := rfl
@[simp] theorem letters_neg (p : Row ι) : letters (neg p) = letters p := by
  induction p with
  | nil => rfl
  | cons t p ih => rcases t with ⟨b, w⟩; simp [letters, neg] at ih ⊢; exact ih

@[simp] theorem letters_sub (p q : Row ι) : letters (sub p q) = letters p + letters q := by simp [sub]
@[simp] theorem letters_twice (p : Row ι) : letters (twice p) = letters p + letters p := by simp [twice]
@[simp] theorem letters_transpose (p : Row (Symbol d k)) : letters (transpose p) = letters p := by
  induction p with
  | nil => rfl
  | cons t p ih => rcases t with ⟨b, w⟩; simp [letters, transpose] at ih ⊢; exact ih

private theorem letters_mul_map (b : Bool) (w : List ι) (q : Row ι) :
    letters (q.map fun (c, v) => (xor b c, v ++ w)) = letters q + q.length * w.length := by
  induction q with
  | nil => simp [letters]
  | cons t q ih =>
    rcases t with ⟨c, v⟩
    change (v ++ w).length + letters (q.map fun (c, v) => (xor b c, v ++ w)) =
      v.length + letters q + (q.length + 1) * w.length
    rw [ih, List.length_append, Nat.add_mul, one_mul]
    omega

@[simp] theorem letters_mul (p q : Row ι) :
    letters (mul p q) = p.length * letters q + q.length * letters p := by
  induction p with
  | nil => simp [mul, letters]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change letters ((q.map fun (c, v) => (xor b c, v ++ w)) ++ mul p q) =
      (p.length + 1) * letters q + q.length * (w.length + letters p)
    rw [letters_append, letters_mul_map, ih, Nat.add_mul, Nat.mul_add, one_mul]
    ring

@[simp] theorem letters_comm (p q : Row ι) : letters (comm p q) =
    2 * (p.length * letters q + q.length * letters p) := by
  simp [comm]
  ring

private theorem letters_ofFn {t : ℕ} (a : Fin t → Bool × List ι) :
    letters (List.ofFn a) = ∑ i, (a i).2.length := by
  induction t with
  | zero => simp [letters]
  | succ t ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (a 0).2.length + letters (List.ofFn fun i : Fin t => a i.succ) = _
    rw [ih]

private theorem length_flatten_ofFn {t : ℕ} (f : Fin t → List ι) :
    (List.ofFn f).flatten.length = ∑ i, (f i).length := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih, Fin.sum_univ_succ]

@[simp] theorem length_bitRowAt (ell : ℕ) (r : Fin k) (j : Fin d) :
    (bitRowAt ell r j).length = 82 := by simp [bitRowAt, signRow]

@[simp] theorem letters_bitRowAt (ell : ℕ) (r : Fin k) (j : Fin d) :
    letters (bitRowAt ell r j) = 324 * ell + 216 := by
  simp [bitRowAt, signRow]
  ring

@[simp] theorem length_bitRow (i : Fin (d * (k * n))) : (bitRow i).length = 82 := by
  obtain ⟨ell, r, j, rfl⟩ := MatrixWord.index_surjective i
  simp [bitRow, MatrixWord.index]

theorem letters_bitRow_le (i : Fin (d * (k * (n + 1)))) : letters (bitRow i) ≤ 400 * (n + 1) := by
  obtain ⟨ell, r, j, rfl⟩ := MatrixWord.index_surjective i
  simp only [bitRow, MatrixWord.index, Equiv.symm_apply_apply, letters_bitRowAt]
  have := ell.isLt
  omega

@[simp] theorem length_slotWord (i : ℕ) : (slotWord (d := d) (k := k) i).length = 2 * i + 1 := by
  simp [slotWord]
  omega

@[simp] theorem length_coverWord (i : ℕ) : (coverWord (d := d) (k := k) i).length = 2 * i + 1 := by
  simp [coverWord]
  omega

@[simp] theorem length_seedRow {L : ℕ} (p : Row (Fin L)) :
    (seedRow (d := d) (k := k) p).length = p.length := by simp [seedRow]

private theorem slotWord_flatMap_length {L : ℕ} (w : List (Fin L)) :
    (w.flatMap (fun i => slotWord (d := d) (k := k) i.val)).length ≤ (2 * L + 1) * w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.flatMap_cons, List.length_append, length_slotWord, List.length_cons, Nat.mul_add, mul_one]
    exact Nat.add_le_add (by have := i.isLt; omega) ih |>.trans_eq (add_comm _ _)

theorem letters_seedRow_le {L : ℕ} (p : Row (Fin L)) :
    letters (seedRow (d := d) (k := k) p) ≤ p.length + (2 * L + 1) * letters p := by
  induction p with
  | nil => simp [seedRow, letters]
  | cons t p ih =>
    rcases t with ⟨b, w⟩
    change (Symbol.E :: w.flatMap (fun i => slotWord (d := d) (k := k) i.val)).length +
      letters (seedRow p) ≤ (p.length + 1) + (2 * L + 1) * (w.length + letters p)
    rw [List.length_cons, Nat.mul_add]
    have hw := slotWord_flatMap_length (d := d) (k := k) w
    omega

private theorem seed_lt_size (s : ListOfRows (d * (k * (n + 1)))) (r : Fin s.rows.length) :
    s.rows[r].length + letters s.rows[r] ≤ s.size := by
  have hm : s.rows[r] ∈ s.rows := List.getElem_mem r.isLt
  have hh : s.rows[r].length + letters s.rows[r] ∈
      s.rows.map (fun p => p.length + letters p) := List.mem_map.mpr ⟨_, hm, rfl⟩
  have hs := List.le_sum_of_mem hh
  unfold ListOfRows.size
  omega

theorem length_checks (d k m L t : ℕ) : (checks d k m L t).length = 3 + 6 * m + m * m + L + t + d * k := by
  simp only [checks, List.length_append, List.length_cons, List.length_nil, length_flatten_ofFn,
    List.length_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

/-- A common quadratic bound for the number of terms and the number of letter
occurrences in a signed row. It is independent of the ambient dimension. -/
def rowBound (n seedSize : ℕ) : ℕ := 200000 * (seedSize + n + 1) ^ 2


theorem rowCount_eq (s : ListOfRows (d * (k * (n + 1)))) : (rows s).length =
    3 + 6 * (d * (k * (n + 1))) + (d * (k * (n + 1))) * (d * (k * (n + 1))) +
      s.L + s.rows.length + d * k := by simp only [rows, List.length_map, length_checks]

private theorem size_succ_le_square (n S : ℕ) : S + n + 1 ≤ (S + n + 1) ^ 2 := by
  have h : 1 ≤ S + n + 1 := by omega
  simpa only [one_mul, pow_two] using Nat.mul_le_mul_right (S + n + 1) h

/-- The spellings have at most quadratically many terms per row. -/
theorem length_spell_le (s : ListOfRows (d * (k * (n + 1))))
    (c : Check d k (d * (k * (n + 1))) s.L s.rows.length) :
    (spell s c).length ≤ rowBound n s.size := by
  have hL : s.L ≤ s.size := by unfold ListOfRows.size; omega
  have hsize : s.size + n + 1 ≤ rowBound n s.size := by
    unfold rowBound
    exact (size_succ_le_square n s.size).trans (by omega)
  have hconst : 200000 ≤ rowBound n s.size := by
    unfold rowBound
    have h := size_succ_le_square n s.size
    omega
  cases c <;> simp only [spell, length_sub, length_mono, length_oneRow, length_atom, length_comm,
    length_transpose, length_twice, length_bitRow, length_mul, length_seedRow, List.length_ofFn]
  all_goals try omega
  case seed r => have := seed_lt_size s r; omega

/-- Count every letter occurrence, including repetitions inside a monomial. -/
theorem letters_spell_le (s : ListOfRows (d * (k * (n + 1))))
    (c : Check d k (d * (k * (n + 1))) s.L s.rows.length) :
    letters (spell s c) ≤ rowBound n s.size := by
  let q := s.size + n + 1
  have hL : s.L ≤ q := by unfold q ListOfRows.size; omega
  have hq : 1 ≤ q := by unfold q; omega
  have hsq : q ≤ q ^ 2 := size_succ_le_square n s.size
  have hbit (i : Fin (d * (k * (n + 1)))) : letters (bitRow i) ≤ 400 * q :=
    (letters_bitRow_le i).trans (by unfold q; omega)
  have hslot (i : Fin s.L) : i.val ≤ q := i.isLt.le.trans hL
  have hpin (i : Fin (d * (k * (n + 1)))) : i.val ≤ q := i.isLt.le.trans (s.slots.trans hL)
  change _ ≤ 200000 * q ^ 2
  cases c <;> simp only [spell, letters_sub, letters_mono, letters_oneRow, letters_atom, letters_comm,
    letters_transpose, letters_twice, letters_mul, length_sub, length_mono, length_atom,
    length_twice, length_bitRow, List.length_cons, List.length_nil, length_slotWord, zero_add, add_zero,
    one_mul, mul_one]
  case inverseU => omega
  case inverseJ => omega
  case cover =>
    rw [letters_ofFn]
    simp only [length_coverWord]
    calc
      _ ≤ ∑ _i : Fin s.L, (2 * q + 1) := Finset.sum_le_sum fun i _ => by omega
      _ = s.L * (2 * q + 1) := by simp
      _ ≤ q * (2 * q + 1) := Nat.mul_le_mul_right _ hL
      _ ≤ _ := by nlinarith only [hsq]
  case symmetry i => have := hbit i; omega
  case idempotence i => have := hbit i; omega
  case commute i j => have := hbit i; have := hbit j; omega
  case commuteE i => have := hbit i; omega
  case commuteD i => have := hbit i; omega
  case commuteJ i => have := hbit i; omega
  case decodeE i => have := hslot i; omega
  case seed r =>
    have hp := seed_lt_size s r
    have hs : s.size ≤ q := by unfold q; omega
    calc
      _ ≤ s.rows[r].length + (2 * s.L + 1) * letters s.rows[r] := letters_seedRow_le _
      _ ≤ q + (2 * q + 1) * q := by gcongr <;> omega
      _ ≤ _ := by nlinarith only [hsq]
  case pin i => have := hbit i; have := hpin i; omega
  case digit j r => have := hbit (MatrixWord.index (Fin.last n) r j); omega

/-- Both row sizes are bounded before compilation to individual ticks. -/
theorem row_size_le (s : ListOfRows (d * (k * (n + 1)))) (p : Row (Symbol d k))
    (hp : p ∈ rows s) : p.length ≤ rowBound n s.size ∧ letters p ≤ rowBound n s.size := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨length_spell_le s c, letters_spell_le s c⟩

/-- The number of rows is quadratic in the seed size, since it includes a
commutator for each ordered pair of bits. -/
theorem rowCount_le (s : ListOfRows (d * (k * (n + 1)))) :
    (rows s).length ≤ s.size ^ 2 + 9 * s.size + 3 := by
  have hL : s.L ≤ s.size := by unfold ListOfRows.size; omega
  have ht : s.rows.length ≤ s.size := by unfold ListOfRows.size; omega
  have hm := s.slots.trans hL
  have hdk : d * k ≤ s.size := by
    apply le_trans _ hm
    rw [← Nat.mul_assoc]
    simpa only [mul_one] using Nat.mul_le_mul_left (d * k) (show 1 ≤ n + 1 by omega)
  have hsq := Nat.mul_le_mul hm hm
  rw [rowCount_eq, pow_two]
  omega

end Networks.MatrixRender
