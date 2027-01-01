import Networks.MatrixWordBits
import Networks.MatrixTruncateTypes
import Mathlib.Logic.Equiv.Fin.Basic

/-! Serialize words in digit order, with coordinates interleaved within each bit. -/

namespace Networks.MatrixWord

open MatrixTruncate MatrixLowerClock
open scoped BigOperators

variable {d k n : ℕ}

private def timeEquiv (k n : ℕ) : Fin n × Fin k ≃ Fin (k * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n k))

private def interleaveEquiv (d t : ℕ) : Fin t × Fin d ≃ Fin (d * t) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm t d))

/-- The order on indices is digit, bit within the digit, then coordinate. -/
def indexEquiv (d k n : ℕ) : Fin n × Fin k × Fin d ≃ Fin (d * (k * n)) :=
  (Equiv.prodAssoc (Fin n) (Fin k) (Fin d)).symm.trans
    (((timeEquiv k n).prodCongr (Equiv.refl (Fin d))).trans (interleaveEquiv d (k * n)))

/-- The position of bit `r` of digit `ell` of coordinate `j`. -/
def index (ell : Fin n) (r : Fin k) (j : Fin d) : Fin (d * (k * n)) :=
  indexEquiv d k n (ell, r, j)

@[simp] theorem index_val (ell : Fin n) (r : Fin k) (j : Fin d) :
    (index ell r j).val = d * (k * ell.val + r.val) + j.val := by
  change (j.val + d * (r.val + k * ell.val)) = _
  ring

theorem index_surjective (q : Fin (d * (k * n))) :
    ∃ (ell : Fin n) (r : Fin k) (j : Fin d), index ell r j = q := by
  obtain ⟨⟨ell, r, j⟩, h⟩ := (indexEquiv d k n).surjective q
  exact ⟨ell, r, j, h⟩

/-- Read bits in chronological order with coordinates interleaved. -/
def encode (w : Word d k n) (q : Fin (d * (k * n))) : Bool :=
  let (ell, r, j) := (indexEquiv d k n).symm q
  digitBits (w ell j) r

@[simp] theorem encode_index (w : Word d k n) (ell : Fin n) (r : Fin k) (j : Fin d) :
    encode w (index ell r j) = digitBits (w ell j) r := by
  simp [encode, index]

theorem encode_at (w : Word d k n) (ell : Fin n) (r : Fin k) (j : Fin d) :
    encode w (index ell r j) = (w ell j).val.testBit (k - 1 - r.val) :=
  encode_index w ell r j

/-- Recover each digit from the `k` bits of its coordinate. -/
def decode (u : Fin (d * (k * n)) → Bool) : Word d k n :=
  fun ell j => (digitEquiv k).symm (fun r => u (index ell r j))

/-- Finite base-`2^k` digit words and chronological interleaved bit words. -/
def equiv (d k n : ℕ) : Word d k n ≃ (Fin (d * (k * n)) → Bool) where
  toFun := encode
  invFun := decode
  left_inv w := by
    funext ell j
    have he : (fun r : Fin k => encode w (index ell r j)) = digitEquiv k (w ell j) := by
      funext r
      rw [encode_index, digitEquiv_apply]
    change (digitEquiv k).symm (fun r => encode w (index ell r j)) = _
    rw [he, Equiv.symm_apply_apply]
  right_inv u := by
    funext q
    obtain ⟨ell, r, j, rfl⟩ := index_surjective q
    rw [encode_index]
    exact congrFun ((digitEquiv k).apply_symm_apply (fun r => u (index ell r j))) r

@[simp] theorem equiv_apply (w : Word d k n) : equiv d k n w = encode w := rfl

@[simp] theorem equiv_symm_apply (u : Fin (d * (k * n)) → Bool) :
    (equiv d k n).symm u = decode u := rfl

/-- The first `n` complete digits form the initial interval of bit indices. -/
def prefixIndex (d k n : ℕ) (q : Fin (d * (k * n))) : Fin (d * (k * (n + 1))) :=
  q.castLE (Nat.mul_le_mul_left d (Nat.mul_le_mul_left k (Nat.le_succ n)))

@[simp] theorem prefixIndex_index (ell : Fin n) (r : Fin k) (j : Fin d) :
    prefixIndex d k n (index ell r j) = index ell.castSucc r j := by
  apply Fin.ext
  simp [prefixIndex]

@[simp] theorem encode_prefix (w : Word d k (n + 1)) (q : Fin (d * (k * n))) :
    encode (prefixWord w) q = encode w (prefixIndex d k n q) := by
  obtain ⟨ell, r, j, rfl⟩ := index_surjective q
  simp only [encode_index, prefixIndex_index, prefixWord]

/-- The inverse also respects restriction to complete digits. -/
theorem decode_prefix (u : Fin (d * (k * (n + 1))) → Bool) :
    prefixWord (decode u) = decode (fun q => u (prefixIndex d k n q)) := by
  funext ell j
  change (digitEquiv k).symm (fun r => u (index ell.castSucc r j)) =
    (digitEquiv k).symm (fun r => u (prefixIndex d k n (index ell r j)))
  simp only [prefixIndex_index]

/-- One coordinate's bits, extended by zeros after the end of the word. -/
def coordinateStream (u : Fin (d * (k * n)) → Bool) (j : Fin d) (t : ℕ) : Bool :=
  if h : t < k * n then u (interleaveEquiv d (k * n) (⟨t, h⟩, j)) else false

@[simp] theorem coordinateStream_bit (u : Fin (d * (k * n)) → Bool)
    (ell : Fin n) (r : Fin k) (j : Fin d) :
    coordinateStream u j (k * ell.val + r.val) = u (index ell r j) := by
  have h : (timeEquiv k n (ell, r)).val = k * ell.val + r.val := by
    change r.val + k * ell.val = _
    ac_rfl
  have ht : k * ell.val + r.val < k * n := h ▸ (timeEquiv k n (ell, r)).isLt
  have he : (⟨k * ell.val + r.val, ht⟩ : Fin (k * n)) = timeEquiv k n (ell, r) := Fin.ext h.symm
  rw [coordinateStream, dite_eq_left ht, he]
  rfl

/-- The digit decodes as the corresponding block of the coordinate stream. -/
theorem decode_digit (u : Fin (d * (k * n)) → Bool) (ell : Fin n) (j : Fin d) :
    (decode u ell j).val = prefixNumerator (coordinateStream u j) k (k * ell.val) :=
  digitEquiv_symm_val _ _ _ (coordinateStream_bit u ell · j)

/-- Encode a word, extract a coordinate stream, and recover the original digit. -/
theorem encode_digit (w : Word d k n) (ell : Fin n) (j : Fin d) :
    (w ell j).val = prefixNumerator (coordinateStream (encode w) j) k (k * ell.val) := by
  have h := decode_digit (encode w) ell j
  rw [show decode (encode w) = w from (equiv d k n).symm_apply_apply w] at h
  exact h

end Networks.MatrixWord

#print axioms Networks.MatrixWord.digit_eq_sum
#print axioms Networks.MatrixWord.testBit_prefixNumerator
#print axioms Networks.MatrixWord.index_surjective
#print axioms Networks.MatrixWord.equiv
#print axioms Networks.MatrixWord.encode_prefix
#print axioms Networks.MatrixWord.decode_digit
