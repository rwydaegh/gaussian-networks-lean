import Networks.SeedRowsModel

/-! A finite integer polynomial compiler for a Boolean circuit and its signed
triple tests. The bounds count the actual printed words, including repetitions. -/

namespace Networks.SeedRows

open Networks.MatrixClock Networks.MatrixPrintWords Networks.SeedCircuit
open Networks.SeedRows.Polynomial
open scoped Matrix Matrix.Norms.Frobenius

variable {m l N : ℕ}

def commRows (m w l : ℕ) : List (Polynomial (Slots m w l)) :=
  (List.finRange w).flatMap fun i => (List.finRange w).map (commRow m l i)

def branches : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

@[simp] theorem mem_branches (b c : Bool) : (b, c) ∈ branches := by
  cases b <;> cases c <;> simp [branches]

def gateRows (C : Circuit m) (l : ℕ) : List (Polynomial (Slots m C.n l)) :=
  (List.finRange C.n).flatMap fun i => branches.map fun (b, c) => gateRow C l i b c

def signRows (m : ℕ) {w l : ℕ} (rows : List (Candidate w l)) :
    List (Polynomial (Slots m w l)) :=
  rows.flatMap fun row => (List.finRange 4).map (signRow m row)

def compile (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) : MatrixSeed.ListOfRows m where
  L := m + C.n + l + 1
  slots := by omega
  pos := by omega
  rows := commRows m C.n l ++ gateRows C l ++ signRows m rows

@[simp] theorem compile_pinSlot (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (i : Fin m) : Fin.castLE (compile C l rows).slots i = pinSlot C.n l i := rfl

theorem mem_rows_iff (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (p : Polynomial (Slots m C.n l)) :
    p ∈ (compile C l rows).rows ↔
      (∃ i j, commRow m l i j = p) ∨ (∃ i b c, gateRow C l i b c = p) ∨
      (∃ row ∈ rows, ∃ t, signRow m row t = p) := by
  change p ∈ commRows m C.n l ++ gateRows C l ++ signRows m rows ↔ _
  simp only [List.mem_append, or_assoc, commRows, gateRows, signRows,
    List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, Prod.exists, mem_branches]

theorem commRow_mem (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) (i j : Fin C.n) :
    commRow m l i j ∈ (compile C l rows).rows :=
  (mem_rows_iff C l rows _).mpr (Or.inl ⟨i, j, rfl⟩)

theorem gateRow_mem (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (i : Fin C.n) (b c : Bool) : gateRow C l i b c ∈ (compile C l rows).rows :=
  (mem_rows_iff C l rows _).mpr (Or.inr (Or.inl ⟨i, b, c, rfl⟩))

theorem signRow_mem (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    {row : Candidate C.n l} (hr : row ∈ rows) (t : Fin 4) :
    signRow m row t ∈ (compile C l rows).rows :=
  (mem_rows_iff C l rows _).mpr (Or.inr (Or.inr ⟨row, hr, t, rfl⟩))

/-- Every ordered wire pair, every gate branch and every candidate residual is printed. -/
theorem rows_length (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) :
    (compile C l rows).rows.length = C.n ^ 2 + 4 * C.n + 4 * rows.length := by
  simp [compile, commRows, gateRows, signRows, branches, pow_two, Nat.mul_comm, Nat.add_assoc]

theorem row_bounded (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    {p : Polynomial (Slots m C.n l)} (hp : p ∈ (compile C l rows).rows) :
    Bounded p 18 3 := by
  rcases (mem_rows_iff C l rows p).mp hp with ⟨i,j,rfl⟩ | ⟨i,b,c,rfl⟩ | ⟨row,_,t,rfl⟩
  · exact commRow_bounded m l i j
  · exact gateRow_bounded C l i b c
  · exact signRow_bounded m row t

theorem letters_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    {p : Polynomial (Slots m C.n l)} (hp : p ∈ (compile C l rows).rows) :
    letters p ≤ 54 :=
  (row_bounded C l rows hp).letters_le

private theorem sum_map_le {α : Type*} (xs : List α) (f : α → ℕ) {k : ℕ}
    (h : ∀ a ∈ xs, f a ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hx := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add ha hx

/-- All letter occurrences are counted, including repetitions inside a word. -/
theorem total_letters_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) :
    ((compile C l rows).rows.map letters).sum ≤
      54 * (C.n ^ 2 + 4 * C.n + 4 * rows.length) := by
  have h := sum_map_le (compile C l rows).rows letters (fun _ hp => letters_le C l rows hp)
  simpa [rows_length, Nat.mul_comm] using h

/-- Each row contributes at most 18 terms and 54 letters to the encoded size. -/
theorem size_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) :
    (compile C l rows).size ≤
      m + C.n + l + 1 + 73 * (C.n ^ 2 + 4 * C.n + 4 * rows.length) := by
  have h := sum_map_le (compile C l rows).rows (fun p => p.length + letters p)
    (k := 72) (fun p hp => Nat.add_le_add (row_bounded C l rows hp).1 (letters_le C l rows hp))
  rw [rows_length] at h
  unfold MatrixSeed.ListOfRows.size
  rw [rows_length]
  change m + C.n + l + 1 + _ + _ ≤ _
  omega

theorem rows_zero (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (Z : Slots m C.n l → Mat N) (x : Fin m → Bool)
    (hpin : ∀ i, Z (pinSlot C.n l i) = bitMatrix (x i))
    (hbits : ∀ i, wireAssignment Z i = bitMatrix (C.eval x i))
    (hactive : ∀ row ∈ rows, C.eval x row.out = true →
      ∀ t, SeedSigns.defects (signAssignment Z) row.triple t = 0)
    (p : Polynomial (Slots m C.n l)) (hp : p ∈ (compile C l rows).rows) :
    eval Z p = 0 := by
  rcases (mem_rows_iff C l rows p).mp hp with ⟨i,j,rfl⟩ | ⟨i,b,c,rfl⟩ | ⟨row,hr,t,rfl⟩
  · rw [eval_commRow, hbits i, hbits j]
    cases C.eval x i <;> cases C.eval x j <;> simp [bitMatrix]
  · rw [eval_gateRow]
    exact gateTest_zero C Z x hpin hbits i b c
  · rw [eval_signRow, hbits]
    cases h : C.eval x row.out with
    | false => simp [bitMatrix]
    | true => simp [hactive row hr h t]

theorem perfect_of (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (x : Fin m → Bool) (hN : 0 < N) (P : ℕ → Mat N)
    (hP : ∀ i, Capacity.Edge.IsProjection (P i))
    (hactive : ∀ row ∈ rows, C.eval x row.out = true →
      ∀ t, SeedSigns.defects P row.triple t = 0) :
    (compile C l rows).Perfect x := by
  refine ⟨N, hN, assign C l x P, assign_projection C l x P hP, ?_, ?_⟩
  · apply rows_zero C l rows (assign C l x P) x (assign_pin C l x P) (assign_wire C l x P)
    intro row hr ha t
    rw [defects_assign]
    exact hactive row hr ha t
  · intro j
    rw [compile_pinSlot]
    exact assign_pin C l x P j

private theorem sq_sum_nonneg {α : Type*} (f : α → ℝ) (xs : List α) :
    0 ≤ (xs.map fun a => f a ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simpa only [List.map_cons, List.sum_cons] using add_nonneg (sq_nonneg (f a)) ih

private theorem sq_le_sum_of_mem {α : Type*} (f : α → ℝ) {a : α} {xs : List α}
    (h : a ∈ xs) : f a ^ 2 ≤ (xs.map fun a => f a ^ 2).sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simpa only [List.map_cons, List.sum_cons] using
        le_add_of_nonneg_right (sq_sum_nonneg f xs)
    · simpa only [List.map_cons, List.sum_cons] using
        (ih ha).trans (le_add_of_nonneg_left (sq_nonneg (f b)))

theorem loss_nonneg (s : MatrixSeed.ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N) :
    0 ≤ s.loss x Z := by
  exact add_nonneg (sq_sum_nonneg _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_row_le (s : MatrixSeed.ListOfRows m) (x : Fin m → Bool) (Z : Fin s.L → Mat N)
    {p : Polynomial (Fin s.L)} (hp : p ∈ s.rows) : ‖eval Z p‖ ≤ Real.sqrt (s.loss x Z) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (loss_nonneg s x Z)]
  exact (sq_le_sum_of_mem (fun p => ‖eval Z p‖) hp).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem norm_pin_le' (s : MatrixSeed.ListOfRows m) (x : Fin m → Bool)
    (Z : Fin s.L → Mat N) (j : Fin m) :
    ‖Z (Fin.castLE s.slots j) - bitMatrix (x j)‖ ≤ Real.sqrt (s.loss x Z) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (loss_nonneg s x Z)]
  exact (Finset.single_le_sum (f := fun i => ‖Z (Fin.castLE s.slots i) - bitMatrix (x i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left (sq_sum_nonneg _ _))

theorem norm_pin_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) (x : Fin m → Bool)
    (Z : Slots m C.n l → Mat N) (j : Fin m) :
    ‖Z (pinSlot C.n l j) - bitMatrix (x j)‖ ≤ Real.sqrt ((compile C l rows).loss x Z) :=
  norm_pin_le' (compile C l rows) x Z j

theorem norm_comm_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) (x : Fin m → Bool)
    (Z : Slots m C.n l → Mat N) (i j : Fin C.n) :
    ‖wireAssignment Z i * wireAssignment Z j - wireAssignment Z j * wireAssignment Z i‖ ≤
      Real.sqrt ((compile C l rows).loss x Z) := by
  have h := norm_row_le (compile C l rows) x Z (commRow_mem C l rows i j)
  have he := congrArg (fun A : Mat N => ‖A‖) (eval_commRow (m := m) (l := l) Z i j).symm
  exact (le_of_eq he).trans h

theorem norm_gate_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) (x : Fin m → Bool)
    (Z : Slots m C.n l → Mat N) (i : Fin C.n) (b c : Bool) :
    ‖gateTest C Z i b c‖ ≤ Real.sqrt ((compile C l rows).loss x Z) := by
  have h := norm_row_le (compile C l rows) x Z (gateRow_mem C l rows i b c)
  have he := congrArg (fun A : Mat N => ‖A‖) (eval_gateRow C Z i b c).symm
  exact (le_of_eq he).trans h

theorem norm_sign_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l)) (x : Fin m → Bool)
    (Z : Slots m C.n l → Mat N) {row : Candidate C.n l} (hr : row ∈ rows) (t : Fin 4) :
    ‖SeedSigns.defects (signAssignment Z) row.triple t * wireAssignment Z row.out‖ ≤
      Real.sqrt ((compile C l rows).loss x Z) := by
  have h := norm_row_le (compile C l rows) x Z (signRow_mem C l rows hr t)
  have he := congrArg (fun A : Mat N => ‖A‖) (eval_signRow (m := m) Z row t).symm
  exact (le_of_eq he).trans h

/-- The input-gate residual uses both a row equation and its external pin equation. -/
theorem norm_residual_le (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))
    (x : Fin m → Bool) (Z : Slots m C.n l → Mat N) (i : Fin C.n) :
    ‖C.residual x (wireAssignment Z) i‖ ≤ 2 * Real.sqrt ((compile C l rows).loss x Z) := by
  let e := Real.sqrt ((compile C l rows).loss x Z)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hw (b c : Bool) : ‖gateTest C Z i b c‖ ≤ e := norm_gate_le C l rows x Z i b c
  have hc := gateTest_correct C Z x i
  cases h : C.gate i with
  | input j =>
    simp only [h] at hc
    have hbit : C.eval x i = x j := by rw [C.eval_eq, h]; rfl
    have hr : ‖C.residual x (wireAssignment Z) i‖ =
        ‖wireAssignment Z i - bitMatrix (x j)‖ := by
      cases hj : x j <;>
        simp [Circuit.residual, Circuit.correct, h, hbit, hj, Gate.parents, choice, bitMatrix,
          norm_sub_rev]
    rw [hr, ← sub_add_sub_cancel _ (Z (pinSlot C.n l j)), ← hc]
    exact (norm_add_le _ _).trans ((add_le_add (hw false false)
      (norm_pin_le C l rows x Z j)).trans (by change e + e ≤ 2 * e; linarith))
  | const d =>
    simp only [h] at hc
    rw [← hc]
    exact (hw false false).trans (by change e ≤ 2 * e; linarith)
  | unary f a =>
    simp only [h] at hc
    rw [← hc]
    exact (hw (C.value x a) false).trans (by change e ≤ 2 * e; linarith)
  | binary f a d =>
    simp only [h] at hc
    rw [← hc]
    exact (hw (C.value x a) (C.value x d)).trans (by change e ≤ 2 * e; linarith)

end Networks.SeedRows
