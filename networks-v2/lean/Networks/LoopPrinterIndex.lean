import Networks.SeedTableauCandidates

/-! Address arithmetic for the lexicographic signed triples in the selector tape. -/

namespace Networks.LoopPrinter

open SeedSelector
open HaltingLCS.ExplicitCompiler (tuples tuples_length)

private theorem block_read {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a, (f a).length = m) {i j : ℕ} (hi : i < l.length) (hj : j < m) :
    (l.flatMap f)[i * m + j]? = (f l[i])[j]? := by
  have ha : ((l.take i).flatMap f).length = i * m := by
    simp [List.length_flatMap, hf, List.map_const', Nat.min_eq_left hi.le]
  have hb : (l.take i ++ l[i] :: l.drop (i+1)) = l := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv_lhs => rw [← hb, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right (by rw [ha]; omega), ha, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [hf]; exact hj)]

private theorem tuple_cons (B d i j : ℕ) (hi : i < B) (hj : j < B ^ d) :
    (tuples B (d + 1))[i * B ^ d + j]? =
      ((tuples B d)[j]?).map (List.cons i) := by
  rw [tuples, block_read _ _ _ (by simp [tuples_length])
    (by simpa using hi) hj, List.getElem_range, List.getElem?_map]

private theorem tuple_three (B i j k : ℕ) (hi : i < B) (hj : j < B) (hk : k < B) :
    (tuples B 3)[i * B ^ 2 + (j * B + k)]? = some [i, j, k] := by
  have hjk : j * B + k < B ^ 2 := by
    rw [pow_two]
    exact (Nat.add_lt_add_left hk _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right B hj)
  have hmid := tuple_cons B 1 j k hj (by simpa using hk)
  have hend := tuple_cons B 0 k 0 hk (by simp)
  simp only [pow_one] at hmid
  simp only [pow_zero, mul_one, add_zero] at hend
  rw [tuple_cons B 2 i _ hi hjk, hmid, hend]
  rfl

private theorem tuple_digits {B n : ℕ} (hn : n < B ^ 3) :
    (tuples B 3)[n]? = some [n / B / B, n / B % B, n % B] := by
  have hB : 0 < B := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have hi : n / B / B < B := by
    rw [Nat.div_lt_iff_lt_mul hB, Nat.div_lt_iff_lt_mul hB]
    simpa [pow_succ] using hn
  have he : n / B / B * B ^ 2 + (n / B % B * B + n % B) = n := by
    rw [pow_two, ← mul_assoc, ← add_assoc, ← add_mul, Nat.div_add_mod', Nat.div_add_mod']
  conv_lhs => rw [← he]
  exact tuple_three _ _ _ _ hi (Nat.mod_lt _ hB) (Nat.mod_lt _ hB)

/-- The low bit gives the sign. The next three base-`B` digits, from most to
least significant, give the three signed variable slots. -/
theorem get_candidates (B : ℕ) (j : Fin (candidates B).length) :
    (candidates B).get j =
      (j.val / 2 / B / B, j.val / 2 / B % B, j.val / 2 % B, decide (j.val % 2 = 1)) := by
  obtain ⟨j, hidx⟩ := j
  have hj := hidx
  rw [length_candidates] at hj
  have hn : j / 2 < B ^ 3 := by omega
  have hlen : j / 2 < (tuples B 3).length := by simpa [tuples_length] using hn
  have ht := tuple_digits hn
  rw [List.getElem?_eq_getElem hlen, Option.some.injEq] at ht
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem hidx]
  change (candidates B)[j]? = some (j / 2 / B / B, j / 2 / B % B, j / 2 % B, decide (j % 2 = 1))
  unfold candidates
  conv_lhs => rw [← Nat.div_add_mod' j 2]
  rw [block_read _ _ 2 ?_ hlen (Nat.mod_lt j (by decide)), ht]
  · rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> rfl
  · exact fun _ => rfl

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.get_candidates
