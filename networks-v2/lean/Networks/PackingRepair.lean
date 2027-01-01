import Networks.PackingCompress

/-! Simultaneous repair of an almost orthogonal family of real projections.
All distances below are squared normalized Hilbert--Schmidt distances.
The ambient matrix algebra is unchanged throughout the construction. -/

noncomputable section

namespace Networks.Packing

open Matrix Capacity.Edge Expansion.Projection GraphUpper
open scoped Classical

variable {I : Type} {n : ℕ}

private theorem sum_mul_member (R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0)
    (j : I) (hj : j ∈ s) :
    (∑ i ∈ s, (R i).val) * (R j).val = (R j).val := by
  rw [Matrix.sum_mul, Finset.sum_eq_single j]
  · exact (R j).property.2
  · exact fun i hi hij => ho i hi j hj hij
  · exact fun h => (h hj).elim

/-- A sum of pairwise orthogonal projections is a projection. -/
theorem sum_projection (R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0) :
    IsProjection (∑ i ∈ s, (R i).val) := by
  constructor
  · simp only [transpose_sum, (R _).property.1]
  · rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j hj => sum_mul_member R s ho j hj

private def remaining (R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0) :
    Assignment (Fin n) :=
  ⟨1 - ∑ i ∈ s, (R i).val, complement_projection _ (sum_projection R s ho)⟩

private theorem remaining_mul (R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0)
    (i : I) (hi : i ∈ s) :
    (remaining R s ho).val * (R i).val = 0 := by
  simp only [remaining, sub_mul, one_mul, sum_mul_member R s ho i hi, sub_self]

private theorem ortho_symm (A B : Assignment (Fin n))
    (h : A.val * B.val = 0) : B.val * A.val = 0 := by
  simpa only [transpose_mul, A.property.1, B.property.1, transpose_zero] using
    congrArg Matrix.transpose h

/-- Extend an orthogonal family by one projection in the unused space. -/
private theorem extend_orthogonal (R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0)
    (a : I) (ha : a ∉ s) (B : Assignment (Fin n))
    (hb : B.val * (remaining R s ho).val = B.val) :
    ∃ T : I → Assignment (Fin n), T a = B ∧ (∀ i ∈ s, T i = R i) ∧
      ∀ i ∈ insert a s, ∀ j ∈ insert a s, i ≠ j → (T i).val * (T j).val = 0 := by
  let T (i : I) := if i = a then B else R i
  have ha' : T a = B := by simp [T]
  have hs : ∀ i ∈ s, T i = R i := fun i hi =>
    by simp [T, show i ≠ a from fun h => ha (h ▸ hi)]
  have hz (i : I) (hi : i ∈ s) : B.val * (R i).val = 0 := by
    rw [← hb, Matrix.mul_assoc, remaining_mul R s ho i hi, Matrix.mul_zero]
  refine ⟨T, ha', hs, ?_⟩
  intro i hi j hj hij
  rcases Finset.mem_insert.mp hi with hia | his <;>
    rcases Finset.mem_insert.mp hj with hja | hjs
  · exact (hij (hia.trans hja.symm)).elim
  · rw [hia, ha', hs _ hjs, hz _ hjs]
  · rw [hja, hs _ his, ha']
    exact ortho_symm _ _ (hz _ his)
  · rw [hs _ his, hs _ hjs]
    exact ho _ his _ hjs hij

private theorem sqNorm_sum_card_le (s : Finset I)
    (M : I → Matrix (Fin n) (Fin n) ℝ) {m : ℕ} (hm : s.card ≤ m)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ i ∈ s, sqNorm (M i) ≤ D) :
    sqNorm (∑ i ∈ s, M i) ≤ (m : ℝ) ^ 2 * D := by
  refine (sqNorm_sum_bound s M h).trans (mul_le_mul_of_nonneg_right ?_ hD)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 2

/-- Bound the error to the next original projection from the previously
repaired projections. The sum has at most `m` terms, regardless of `n`. -/
private theorem step_error (P R : I → Assignment (Fin n)) (s : Finset I)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0)
    (a : I) (ha : a ∉ s) {m : ℕ} (hm : s.card ≤ m)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (herr : ∀ i ∈ s, sqNorm ((R i).val - (P i).val) ≤ K * D)
    (hp : ∀ i j, i ≠ j → sqNorm ((P i).val * (P j).val) ≤ D) :
    sqNorm ((1 - (remaining R s ho).val) * (P a).val) ≤
      (m : ℝ)^2 * ((2 * K + 2) * D) := by
  simp only [remaining, sub_sub_cancel, Matrix.sum_mul]
  refine sqNorm_sum_card_le s (fun i => (R i).val * (P a).val) hm
    (by positivity) ?_
  intro i hi
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have he : (R i).val * (P a).val =
      ((R i).val - (P i).val) * (P a).val + (P i).val * (P a).val := by
    rw [sub_mul, sub_add_cancel]
  rw [he]
  refine (sqNorm_add_le _ _).trans ?_
  have h1 := (right_contract ((R i).val - (P i).val) (P a)).trans (herr i hi)
  linarith only [h1, hp i a hia]

/-- For at most `m` indices, orthogonalize without a completeness constraint. -/
private theorem orthogonalize (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I : Type} (s : Finset I), s.card ≤ m →
      ∀ {n : ℕ}, 0 < n → ∀ (P : I → Assignment (Fin n)) (D : ℝ), 0 ≤ D →
      (∀ i j, i ≠ j → sqNorm ((P i).val * (P j).val) ≤ D) →
      ∃ R : I → Assignment (Fin n),
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i).val * (R j).val = 0) ∧
        ∀ i ∈ s, sqNorm ((R i).val - (P i).val) ≤ K * D := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro I s hm n _ P D _ _
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨P, by simp [hs], by simp [hs]⟩
  | succ m ih =>
    obtain ⟨K, hK, ih⟩ := ih
    refine ⟨K + 10 * (m : ℝ)^2 * (2 * K + 2), by positivity, ?_⟩
    intro I s hm n hn P D hD hp
    rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · exact ⟨P, by simp [h], by simp [h]⟩
    let u := s.erase a
    have hu : u.card ≤ m := by
      rw [show u.card = s.card - 1 from Finset.card_erase_of_mem ha]
      omega
    have ha' : a ∉ u := Finset.notMem_erase _ _
    obtain ⟨R, ho, herr⟩ := ih u hu hn P D hD hp
    obtain ⟨B, _, hb, hB⟩ := compress_close hn (remaining R u ho) (P a)
    obtain ⟨T, ht, hsame, horth⟩ := extend_orthogonal R u ho a ha' B hb
    have hstep := step_error P R u ho a ha' hu hK hD herr hp
    have hs : insert a u = s := Finset.insert_erase ha
    rw [← hs]
    refine ⟨T, horth, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with hia | hiu
    · rw [hia, ht]
      linarith only [hB, hstep, mul_nonneg hK hD]
    · rw [hsame i hiu]
      refine (herr i hiu).trans (mul_le_mul_of_nonneg_right ?_ hD)
      exact le_add_of_nonneg_right (by positivity)

/-- Simultaneous projective repair. Orthogonalize all but one projection,
then use the entire unused space for the last outcome. Completeness of
the original family controls the error at this last outcome. -/
theorem repair (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I : Type} [Fintype I] [Nonempty I], Fintype.card I ≤ m →
      ∀ {n : ℕ}, 0 < n → ∀ (P : I → Assignment (Fin n)) (D : ℝ), 0 ≤ D →
      sqNorm ((∑ i, (P i).val) - 1) ≤ D →
      (∀ i j, i ≠ j → sqNorm ((P i).val * (P j).val) ≤ D) →
      ∃ R : I → Assignment (Fin n), (∑ i, (R i).val) = 1 ∧
        (∀ i j, i ≠ j → (R i).val * (R j).val = 0) ∧
        (∀ i, sqNorm ((R i).val - (P i).val) ≤ K * D) := by
  obtain ⟨K, hK, horth⟩ := orthogonalize m
  refine ⟨K + (2 + 2 * (m : ℝ)^2 * K), by positivity, ?_⟩
  intro I _ _ hm n hn P D hD hc hp
  let a := Classical.arbitrary I
  let u := (Finset.univ : Finset I).erase a
  have ha : a ∉ u := Finset.notMem_erase _ _
  have hu : u.card ≤ m := (Finset.card_le_univ u).trans hm
  obtain ⟨R, ho, herr⟩ := horth u hu hn P D hD hp
  let B := remaining R u ho
  obtain ⟨T, ht, hsame, htorth⟩ := extend_orthogonal R u ho a ha B B.property.2
  have hs : insert a u = Finset.univ := Finset.insert_erase (Finset.mem_univ a)
  rw [hs] at htorth
  have hsum (X : I → Assignment (Fin n)) :
      (∑ i ∈ u, (X i).val) + (X a).val = ∑ i, (X i).val :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  refine ⟨T, ?_, fun i j => htorth i (Finset.mem_univ i) j (Finset.mem_univ j), ?_⟩
  · have htr : (∑ i ∈ u, (T i).val) = ∑ i ∈ u, (R i).val :=
      Finset.sum_congr rfl fun i hi => congrArg Subtype.val (hsame i hi)
    rw [← hsum T, htr, ht]
    exact add_sub_cancel _ _
  · intro i
    by_cases hia : i = a
    · rw [hia, ht]
      have he : B.val - (P a).val =
          -((∑ i, (P i).val) - 1) - ∑ i ∈ u, ((R i).val - (P i).val) := by
        rw [← hsum P, Finset.sum_sub_distrib]
        simp only [B, remaining]
        abel
      have hsumerr := sqNorm_sum_card_le u (fun i => (R i).val - (P i).val)
        hu (mul_nonneg hK hD) herr
      rw [he]
      refine (sqNorm_sub_le _ _).trans ?_
      rw [sqNorm_neg]
      linarith only [hc, hsumerr, mul_nonneg hK hD]
    · have hi : i ∈ u := Finset.mem_erase.mpr ⟨hia, Finset.mem_univ _⟩
      rw [hsame i hi]
      refine (herr i hi).trans (mul_le_mul_of_nonneg_right ?_ hD)
      exact le_add_of_nonneg_right (by positivity)

/-- With squared input errors bounded by `ε²`, the normalized rank of each
repaired outcome changes by at most a constant times `ε²`. -/
theorem repair_with_rank (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I : Type} [Fintype I] [Nonempty I], Fintype.card I ≤ m →
      ∀ {n : ℕ}, 0 < n → ∀ (P : I → Assignment (Fin n)) (ε : ℝ),
      sqNorm ((∑ i, (P i).val) - 1) ≤ ε ^ 2 →
      (∀ i j, i ≠ j → sqNorm ((P i).val * (P j).val) ≤ ε ^ 2) →
      ∃ R : I → Assignment (Fin n), (∑ i, (R i).val) = 1 ∧
        (∀ i j, i ≠ j → (R i).val * (R j).val = 0) ∧
        (∀ i, sqNorm ((R i).val - (P i).val) ≤ K * ε ^ 2) ∧
        (∀ i, |rank (R i) - rank (P i)| ≤ K * ε ^ 2) := by
  obtain ⟨K, hK, h⟩ := repair m
  refine ⟨K, hK, ?_⟩
  intro I _ _ hm n hn P ε hc hp
  obtain ⟨R, hs, ho, he⟩ := h hm hn P (ε ^ 2) (sq_nonneg ε) hc hp
  exact ⟨R, hs, ho, he, fun i => (rank_change (R i) (P i)).trans (he i)⟩

end Networks.Packing
