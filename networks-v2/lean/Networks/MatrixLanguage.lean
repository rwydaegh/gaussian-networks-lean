import Networks.MatrixWord
import Networks.MatrixAdmission
import Networks.RangeRec

/-! Effective enumeration of the interleaved bit prefixes. -/
namespace Networks.MatrixAdmission

open Capacity Networks.MatrixTruncate
variable {d : ℕ}

def serial (g : ℕ → Fin d → QCode) (i n : ℕ) : List Bool :=
  Nat.rec [] (fun t l => l ++ List.ofFn (fun j => bits (g i j) t)) n

def Language (g : ℕ → Fin d → QCode) (u : List Bool) : Prop :=
  ∃ p : ℕ × ℕ, serial g p.1 p.2 = u

theorem serial_length (g : ℕ → Fin d → QCode) (i n : ℕ) :
    (serial g i n).length = d*n := by
  induction n with
  | zero => simp [serial]
  | succ n ih =>
    change (serial g i n ++ List.ofFn (fun j => bits (g i j) n)).length = _
    rw [List.length_append, List.length_ofFn, ih, Nat.mul_succ]

set_option maxHeartbeats 800000 in
theorem serial_comp {g : ℕ → Fin d → QCode} (hg : ∀ j, Computable (fun i => g i j)) :
    Computable₂ (serial g) := by
  apply Computable₂.mk
  have hc : Computable (fun p : (ℕ × ℕ) × (ℕ × List Bool) =>
      List.ofFn (fun j => bits (g p.1.1 j) p.2.1)) :=
    Computable.list_ofFn (f := fun (j : Fin d) (p : (ℕ × ℕ) × (ℕ × List Bool)) => bits (g p.1.1 j) p.2.1)
      (fun j => bits_comp.comp ((hg j).comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec (h := fun (p : ℕ × ℕ) (q : ℕ × List Bool) => q.2 ++ List.ofFn (fun j => bits (g p.1 j) q.1))
    Computable.snd (Computable.const ([] : List Bool))
    (Computable.list_append.comp (Computable.snd.comp Computable.snd) hc).to₂

set_option maxHeartbeats 800000 in
theorem language_re {g : ℕ → Fin d → QCode} (hg : ∀ j, Computable (fun i => g i j)) :
    REPred (Language g) := by
  apply Range.re_exists (R := fun (u : List Bool) (p : ℕ × ℕ) => serial g p.1 p.2 = u)
  apply Range.re_of_computable
  apply (Primrec.beq.to_comp.comp ((serial_comp hg).comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)) Computable.fst).of_eq
  intro p
  rfl

theorem language_iff {g : ℕ → Fin d → QCode} (hd : 0 < d) {u : List Bool} {n : ℕ}
    (hu : u.length = d*n) : Language g u ↔ ∃ i, serial g i n = u := by
  constructor
  · rintro ⟨⟨i,l⟩, rfl⟩
    rw [serial_length] at hu
    exact ⟨i, by rw [Nat.eq_of_mul_eq_mul_left hd hu]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(i,n), rfl⟩

theorem serial_get (g : ℕ → Fin d → QCode) (i n : ℕ) (j : Fin d) (r : ℕ)
    (hr : r < n) (h : d*r+j.val < (serial g i n).length) :
    (serial g i n)[d*r+j.val] = bits (g i j) r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha : serial g i (n+1) = serial g i n ++ List.ofFn (fun l => bits (g i l) n) := rfl
    by_cases hn : r = n
    · subst r
      simp only [ha]
      rw [List.getElem_append_right
        (by rw [serial_length]; omega), List.getElem_ofFn]
      congr 2
      apply Fin.ext
      simp only [serial_length]
      omega
    · have hlt : d*r + j.val < (serial g i n).length := by
        rw [serial_length]
        have hl := Nat.mul_le_mul_left d (show r+1 ≤ n by omega)
        rw [Nat.mul_succ] at hl
        omega
      simp only [ha]
      rw [List.getElem_append_left hlt]
      exact ih (by omega) hlt

theorem serial_word (g : ℕ → Fin d → QCode) (i k n : ℕ) :
    serial g i (k*n) = List.ofFn (MatrixWord.encode (word k n (g i))) := by
  apply List.ext_getElem
  · rw [serial_length, List.length_ofFn]
  intro q hq hq'
  have h : q < d*(k*n) := by simpa only [serial_length] using hq
  obtain ⟨l,r,j,hidx⟩ := MatrixWord.index_surjective (⟨q,h⟩ : Fin (d*(k*n)))
  have he : d * (k*l.val + r.val) + j.val = q := by
    simpa only [MatrixWord.index_val] using congrArg Fin.val hidx
  have ht : k*l.val + r.val < k*n := by
    have hh := Nat.mul_le_mul_left k l.isLt
    rw [Nat.mul_succ] at hh
    omega
  have hq'' : d * (k*l.val + r.val) + j.val < (serial g i (k*n)).length := by rwa [he]
  have hs := serial_get g i (k*n) j _ ht hq''
  rw [List.getElem_ofFn]
  change _ = MatrixWord.encode (word k n (g i)) ⟨q,h⟩
  rw [← hidx, MatrixWord.encode_at]
  change _ = (MatrixLowerClock.prefixNumerator (bits (g i j)) k (k*l.val)).testBit (k-1-r.val)
  rw [MatrixWord.testBit_prefixNumerator]
  simpa only [he] using hs

theorem word_iff {g : ℕ → Fin d → QCode} (hd : 0 < d) {k n : ℕ}
    (w : Word d k n) :
    Language g (List.ofFn (MatrixWord.encode w)) ↔ ∃ i, word k n (g i) = w := by
  rw [language_iff hd (n := k*n) (by simp)]
  apply exists_congr
  intro i
  rw [serial_word, List.ofFn_injective.eq_iff]
  exact (MatrixWord.equiv d k n).injective.eq_iff

end Networks.MatrixAdmission
#print axioms Networks.MatrixAdmission.language_re
#print axioms Networks.MatrixAdmission.word_iff
#print axioms Networks.MatrixAdmission.stream_eq
