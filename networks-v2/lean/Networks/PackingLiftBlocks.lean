import Networks.GraphLower

/-!
For a fixed question, extend the measurement to the whole colour set by
zero. Each regular slot holds its outcome on the common block and the
complement on one private block. The last slot collects the unused parts.
-/

noncomputable section

namespace Networks.Packing.Lift

open Expansion Expansion.Projection Graph

variable {k : ℕ} {n : Type} [Fintype n] [DecidableEq n]

section Pad

variable {A : Type} (c : A → Fin k) (F : A → Assignment n)

def pad : Fin k → Assignment n := Function.extend c F (fun _ => zeroAssignment)

theorem pad_apply (hc : Function.Injective c) (a : A) :
    pad c F (c a) = F a :=
  hc.extend_apply _ _ a

theorem pad_zero {i : Fin k} (h : i ∉ Set.range c) :
    pad c F i = zeroAssignment :=
  Function.extend_apply' F _ i h

theorem pad_orthogonal (hc : Function.Injective c)
    (ho : ∀ a b, a ≠ b → (F a).val * (F b).val = 0)
    (i j : Fin k) (hne : i ≠ j) :
    (pad c F i).val * (pad c F j).val = 0 := by
  by_cases hi : i ∈ Set.range c
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range c
    · obtain ⟨b,rfl⟩ := hj
      rw [pad_apply c F hc, pad_apply c F hc]
      exact ho a b (fun h => hne (congrArg c h))
    · rw [pad_zero c F hj]
      simp [zeroAssignment]
  · rw [pad_zero c F hi]
    simp [zeroAssignment]

theorem pad_total [Fintype A] (hc : Function.Injective c) (ht : ∑ a, (F a).val = 1) :
    ∑ i, (pad c F i).val = 1 := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.image c, (pad c F i).val := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      have h : i ∉ Set.range c := by
        rintro ⟨a,rfl⟩
        exact hi (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      rw [pad_zero c F h]
      rfl
    _ = 1 := by rw [Finset.sum_image hc.injOn]; simp only [pad_apply c F hc, ht]

end Pad

section Blocks

abbrev T (k : ℕ) := Fin (k+1)

variable (P : Fin k → Assignment n) (t : T k)

/-- The extra slot has one outcome on each private block. -/
def parts : T k → T k → Assignment n :=
  Fin.insertNth (Fin.last k) (Fin.insertNth t zeroAssignment P) fun i =>
    Fin.insertNth t (P i) (fun j => if j = i then complement (P i) else zeroAssignment)

@[simp] theorem last_common : parts P t (Fin.last k) t = zeroAssignment := by
  simp [parts]

@[simp] theorem last_private (j : Fin k) :
    parts P t (Fin.last k) (t.succAbove j) = P j := by
  simp [parts]

@[simp] theorem regular_common (i : Fin k) : parts P t i.castSucc t = P i := by
  simp [parts, ← Fin.succAbove_last]

@[simp] theorem regular_private (i j : Fin k) :
    parts P t i.castSucc (t.succAbove j) =
      if j = i then complement (P i) else zeroAssignment := by
  simp [parts, ← Fin.succAbove_last]

theorem regular_off (i : Fin k) (u : T k) (hu : u ≠ t) (hui : u ≠ t.succAbove i) :
    parts P t i.castSucc u = zeroAssignment := by
  rcases Fin.eq_self_or_eq_succAbove t u with h | ⟨j,rfl⟩
  · exact (hu h).elim
  · rw [regular_private, ite_eq_right (fun h => hui (congrArg t.succAbove h))]

theorem parts_orthogonal
    (ho : ∀ i j, i ≠ j → (P i).val * (P j).val = 0)
    (s r : T k) (hs : s ≠ r) (u : T k) :
    (parts P t s u).val * (parts P t r u).val = 0 := by
  rcases Fin.eq_self_or_eq_succAbove t u with rfl | ⟨j,rfl⟩
  · cases s using Fin.lastCases with
    | last => simp [zeroAssignment]
    | cast i =>
      cases r using Fin.lastCases with
      | last => simp [zeroAssignment]
      | cast l =>
        rw [regular_common, regular_common]
        exact ho i l fun h => hs (congrArg Fin.castSucc h)
  · cases s using Fin.lastCases with
    | last =>
      cases r using Fin.lastCases with
      | last => exact (hs rfl).elim
      | cast i =>
        by_cases h : j = i
        · subst j
          simp [complement, Matrix.mul_sub, (P i).property.2]
        · simp [h, zeroAssignment]
    | cast i =>
      cases r using Fin.lastCases with
      | last =>
        by_cases h : j = i
        · subst j
          simp [complement, Matrix.sub_mul, (P i).property.2]
        · simp [h, zeroAssignment]
      | cast l =>
        have hil : i ≠ l := fun h => hs (congrArg Fin.castSucc h)
        by_cases h : j = i
        · subst j
          simp [hil, zeroAssignment]
        · simp [h, zeroAssignment]

theorem parts_rank [Nonempty n] (ht : ∑ i, (P i).val = 1) (s : T k) :
    ∑ u, rank (parts P t s u) = 1 := by
  rw [Fin.sum_univ_succAbove _ t]
  cases s using Fin.lastCases with
  | last =>
    simp only [last_common, last_private, rank_zeroAssignment, zero_add]
    simpa [rank, Capacity.Edge.tau, Matrix.trace_sum, Finset.sum_div, Fintype.card_ne_zero]
      using congrArg (fun M : Matrix n n ℝ => M.trace / Fintype.card n) ht
  | cast i =>
    simp only [regular_common, regular_private, apply_ite rank, rank_zeroAssignment]
    simp

omit [DecidableEq n] in
theorem overlap_blocks {B : Type} [Fintype B] [DecidableEq B]
    (X Y : B → Assignment n) :
    overlap (blocks X) (blocks Y) = (∑ u, overlap (X u) (Y u)) / Fintype.card B := by
  simp only [overlap, blocks, ← Matrix.blockDiagonal_mul, Capacity.Edge.tau,
    Matrix.trace_blockDiagonal, Fintype.card_prod, Nat.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [div_div]

theorem parts_overlap (P' : Fin k → Assignment n) (i j : Fin k) (h : i ≠ j) :
    overlap (blocks (parts P t i.castSucc)) (blocks (parts P' t j.castSucc)) =
      overlap (P i) (P' j) / ((k+1 : ℕ) : ℝ) := by
  rw [overlap_blocks, Fin.sum_univ_succAbove _ t]
  have hz (u : Fin k) :
      overlap (parts P t i.castSucc (t.succAbove u))
        (parts P' t j.castSucc (t.succAbove u)) = 0 := by
    by_cases hu : u = i
    · subst u
      simp [h, zeroAssignment, overlap, Capacity.Edge.tau]
    · simp [hu, zeroAssignment, overlap, Capacity.Edge.tau]
  simp only [hz, Finset.sum_const_zero, add_zero, regular_common, T, Fintype.card_fin]

end Blocks

omit [DecidableEq n] in
private theorem clique_vanish {V : Type} (f : T k → V) (Y : V → Assignment n)
    (hz : ∀ s r, s ≠ r → overlap (Y (f s)) (Y (f r)) = 0) :
    loss (clique f) overlap Y = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨⟨s,r⟩, hsr, rfl⟩ := Finset.mem_image.mp he
  exact hz s r (ne_of_lt (Finset.mem_filter.mp hsr).2)

/-- Pairwise zero overlap and equal ranks force exact completeness. -/
theorem sum_one [Nonempty n] (Y : T k → Assignment n)
    (hr : ∀ s, rank (Y s) = 1 / ((k+1 : ℕ) : ℝ))
    (hz : ∀ s r, s ≠ r → overlap (Y s) (Y r) = 0) :
    ∑ s, (Y s).val = 1 := by
  classical
  have he := clique_vanish (id : T k → T k) Y hz
  apply sub_eq_zero.mp
  apply GraphFillers.matrix_zero_of_sqNorm_zero
  have hx := clique_error (f := id) Function.injective_id Y
  rw [he] at hx
  have hc : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
  simpa only [id_eq, hr, Finset.sum_const, Finset.card_univ, T, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div, div_self hc, sub_self, mul_zero, add_zero] using hx

end Networks.Packing.Lift
