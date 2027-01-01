import Networks.GraphCorner
import Networks.CoreScore
import Networks.GraphLayout
import Networks.GraphInput

/-! Squared Hilbert--Schmidt estimates used by the finite graph upper bound. -/

noncomputable section

set_option maxHeartbeats 400000

namespace Networks.GraphUpper

open Matrix Capacity.Edge Networks.Expansion Networks.Expansion.Projection
open scoped Classical

variable {n : Type} [Fintype n] [DecidableEq n]

theorem sqNorm_sub_le (M N : Matrix n n ℝ) :
    sqNorm (M - N) ≤ 2 * sqNorm M + 2 * sqNorm N := by
  have h := sqNorm_nonneg (M + N)
  simp only [sqNorm, transpose_sub, transpose_add, sub_mul, mul_sub, add_mul, mul_add,
    tau, trace_add, trace_sub, add_div, sub_div] at h ⊢
  linarith only [h]

theorem sqNorm_transpose (M : Matrix n n ℝ) : sqNorm Mᵀ = sqNorm M := by
  unfold sqNorm
  rw [transpose_transpose]
  unfold tau
  rw [trace_mul_comm]

theorem sqNorm_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix n n ℝ) :
    sqNorm (∑ i ∈ s, M i) ≤ (s.card : ℝ) * ∑ i ∈ s, sqNorm (M i) := by
  have he (N : Matrix n n ℝ) :
      sqNorm N = (∑ i, ∑ j, (N j i)^2) / (Fintype.card n : ℝ) := by
    simp only [sqNorm, tau, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      transpose_apply, pow_two]
  simp only [he, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm (s := s), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa [Matrix.sum_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun t => M t j i)

theorem sqNorm_sum_bound {ι : Type*} (s : Finset ι) (M : ι → Matrix n n ℝ)
    {D : ℝ} (h : ∀ i ∈ s, sqNorm (M i) ≤ D) :
    sqNorm (∑ i ∈ s, M i) ≤ (s.card : ℝ)^2 * D := by
  refine (sqNorm_sum_le s M).trans ?_
  have hs := Finset.sum_le_sum h
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)
  nlinarith only [this]

theorem orthogonal_split (P : Assignment n) (M : Matrix n n ℝ) :
    sqNorm M = sqNorm (P.val * M) + sqNorm ((1 - P.val) * M) := by
  have h : (P.val * M)ᵀ * (P.val * M) + ((1 - P.val) * M)ᵀ * ((1 - P.val) * M) =
      Mᵀ * M := by
    simp only [transpose_mul, transpose_sub, transpose_one, P.property.1]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.val, P.property.2,
      Matrix.mul_assoc Mᵀ (1 - P.val), ← Matrix.mul_assoc (1 - P.val),
      (complement_projection _ P.property).2]
    noncomm_ring
  simpa only [sqNorm, tau, trace_add, add_div] using
    congrArg (fun N => tau N) h.symm

theorem left_contract (P : Assignment n) (M : Matrix n n ℝ) :
    sqNorm (P.val * M) ≤ sqNorm M := by
  exact (le_add_of_nonneg_right (sqNorm_nonneg _)).trans_eq (orthogonal_split P M).symm

theorem right_contract (M : Matrix n n ℝ) (P : Assignment n) :
    sqNorm (M * P.val) ≤ sqNorm M := by
  rw [← sqNorm_transpose (M * P.val), transpose_mul, P.property.1,
    ← sqNorm_transpose M]
  exact left_contract P Mᵀ

theorem sqNorm_neg (M : Matrix n n ℝ) : sqNorm (-M) = sqNorm M := by
  simp [sqNorm]

theorem sqNorm_add_le (M N : Matrix n n ℝ) :
    sqNorm (M + N) ≤ 2 * sqNorm M + 2 * sqNorm N := by
  simpa only [sub_neg_eq_add, sqNorm_neg] using sqNorm_sub_le M (-N)

theorem sqNorm_three_le (M N P : Matrix n n ℝ) :
    sqNorm (M + N + P) ≤ 3 * (sqNorm M + sqNorm N + sqNorm P) := by
  have h := sqNorm_sum_le (Finset.univ : Finset (Fin 3)) ![M,N,P]
  simpa [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_assoc] using h

theorem edge_le_residual {I J T W : Type} [Fintype J] [Fintype T]
    (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) {a b : I ⊕ W}
    (h : (a,b) ∈ E ∨ (b,a) ∈ E) :
    sqNorm ((Y a).val * (Y b).val) ≤ residual p E Y := by
  have hab : overlap (Y a) (Y b) = overlap (Y b) (Y a) := by
    exact congrArg (fun x : ℝ => x / Fintype.card n) (trace_mul_comm _ _)
  rw [← overlap_eq]
  apply le_trans _ (loss_le_residual p E Y)
  rcases h with h | h
  · exact Finset.single_le_sum (fun e _ => overlap_nonneg (Y e.1) (Y e.2)) h
  · rw [hab]
    exact Finset.single_le_sum (fun e _ => overlap_nonneg (Y e.1) (Y e.2)) h

theorem clique_le_residual {I J T W : Type} [Fintype J] [Fintype T]
    (p : J × T → I) (E : Finset (Edge (I ⊕ W)))
    (Y : I ⊕ W → Assignment n) (j : J) :
    sqNorm ((∑ t, (Y (.inl (p (j,t)))).val) - 1) ≤ residual p E Y := by
  have hs : sqNorm ((∑ t, (Y (.inl (p (j,t)))).val) - 1) ≤
      ∑ k : J, sqNorm ((∑ t, (Y (.inl (p (k,t)))).val) - 1) :=
    Finset.single_le_sum (fun k _ => sqNorm_nonneg _) (Finset.mem_univ j)
  exact hs.trans (le_add_of_nonneg_right
    (show 0 ≤ loss E overlap Y from Finset.sum_nonneg fun e _ => overlap_nonneg _ _))

/-- Isolate one slot of a clique after compression between two projections.
All other slots have small compressed products. -/
theorem isolate_clique {T : Type} [Fintype T] [DecidableEq T]
    (A B : Assignment n) (P : T → Assignment n) (b : T) {D : ℝ}
    (hD : 0 ≤ D)
    (hc : sqNorm ((∑ t, (P t).val) - 1) ≤ D)
    (ho : ∀ t, t ≠ b → sqNorm (A.val * (P t).val * B.val) ≤ D)
    (hab : sqNorm (A.val * B.val) ≤ D) :
    sqNorm (A.val * (P b).val * B.val) ≤
      (3 * ((Fintype.card T : ℝ)^2 + 2)) * D := by
  let U := (Finset.univ : Finset T).erase b
  have hsum : (∑ t ∈ U, (P t).val) + (P b).val = ∑ t, (P t).val := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ b)
  have he : A.val * (P b).val * B.val =
      A.val * ((∑ t, (P t).val) - 1) * B.val +
        -(∑ t ∈ U, A.val * (P t).val * B.val) + A.val * B.val := by
    rw [← hsum]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    noncomm_ring
  have h1 : sqNorm (A.val * ((∑ t, (P t).val) - 1) * B.val) ≤ D :=
    (right_contract _ B).trans ((left_contract A _).trans hc)
  have h2 := sqNorm_sum_bound U (fun t => A.val * (P t).val * B.val)
    (fun t ht => ho t (Finset.mem_erase.mp ht).1)
  have hcard : (U.card : ℝ) ≤ Fintype.card T := by
    exact_mod_cast Finset.card_le_card (Finset.erase_subset b (Finset.univ : Finset T))
  have hu : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hsquare : (U.card : ℝ)^2 ≤ (Fintype.card T : ℝ)^2 := by nlinarith
  have h2' : sqNorm (∑ t ∈ U, A.val * (P t).val * B.val) ≤
      (Fintype.card T : ℝ)^2 * D := h2.trans (mul_le_mul_of_nonneg_right hsquare hD)
  rw [he]
  have h := sqNorm_three_le
    (A.val * ((∑ t, (P t).val) - 1) * B.val)
    (-(∑ t ∈ U, A.val * (P t).val * B.val)) (A.val * B.val)
  rw [sqNorm_neg] at h
  nlinarith only [h, h1, h2', hab]

end Networks.GraphUpper

namespace Networks.Graph

open Matrix Capacity.Edge Expansion Expansion.Projection GraphUpper
open scoped Classical

variable {Q V : Type} [Fintype Q] [Fintype V]

abbrev anchorAssignment {n : ℕ} (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) :=
  Y (.inl (anchorVertex t))
abbrev occurrenceAssignment (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (i : V) :=
  Y (.inl (occurrenceVertex S.question t i))
abbrev graphResidual (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) :=
  residual (id : Clique Q V × Anchor V → Old Q V)
    (edges S.question S.answer S.forbidden) Y

/-- The anchor clique localizes each occurrence to its two permitted anchors. -/
theorem anchor_support (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (i : V) :
    sqNorm ((1 - (anchorAssignment Y t).val -
      (anchorAssignment Y (privateAnchor V t i)).val) *
      (occurrenceAssignment S Y t i).val) ≤
      (2 + 2 * (Count V : ℝ)^2) * graphResidual S Y := by
  let B := privateAnchor V t i
  let A (s : Anchor V) := anchorAssignment Y s
  let P := occurrenceAssignment S Y t i
  let U := ((Finset.univ : Finset (Anchor V)).erase t).erase B
  have hB : B ≠ t := privateAnchor_ne t i
  have hsum1 : (∑ s ∈ (Finset.univ : Finset (Anchor V)).erase t, (A s).val) +
      (A t).val = ∑ s, (A s).val :=
    Finset.sum_erase_add _ _ (Finset.mem_univ t)
  have hsum2 : (∑ s ∈ U, (A s).val) + (A B).val =
      ∑ s ∈ (Finset.univ : Finset (Anchor V)).erase t, (A s).val :=
    Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hB, Finset.mem_univ B⟩)
  have he : (1 - (A t).val - (A B).val) * P.val =
      -(((∑ s, (A s).val) - 1) * P.val) + ∑ s ∈ U, (A s).val * P.val := by
    rw [← hsum1, ← hsum2]
    simp only [← Finset.sum_mul]
    noncomm_ring
  have hc : sqNorm (((∑ s, (A s).val) - 1) * P.val) ≤ graphResidual S Y :=
    (right_contract _ P).trans (clique_le_residual id _ Y (.inl ()))
  have hs : sqNorm (∑ s ∈ U, (A s).val * P.val) ≤
      (U.card : ℝ)^2 * graphResidual S Y := by
    apply sqNorm_sum_bound
    intro s hs
    obtain ⟨hsB, hs'⟩ := Finset.mem_erase.mp hs
    have hst := (Finset.mem_erase.mp hs').1
    exact edge_le_residual id _ Y
      (Or.inr (occurrence_anchor_edge S.question S.answer S.forbidden t i s hst hsB))
  have hcard : (U.card : ℝ) ≤ Count V := by
    have hh : U.card ≤ Count V := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_le_card ((Finset.erase_subset _ _).trans
          (Finset.erase_subset _ _)) : U.card ≤ (Finset.univ : Finset (Anchor V)).card)
    exact_mod_cast hh
  have hcard0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Count V := Nat.cast_nonneg _
  have hsquare : (U.card : ℝ)^2 ≤ (Count V : ℝ)^2 := by nlinarith
  have hD := residual_nonneg id (edges S.question S.answer S.forbidden) Y
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hsquare hD)
  change sqNorm ((1 - (A t).val - (A B).val) * P.val) ≤ _
  rw [he]
  have h := sqNorm_add_le (-(((∑ s, (A s).val) - 1) * P.val))
    (∑ s ∈ U, (A s).val * P.val)
  rw [sqNorm_neg] at h
  nlinarith only [h, hc, hs']

/-- Question completeness eliminates the off-diagonal private-anchor block. -/
theorem private_block (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (i : V) :
    sqNorm ((anchorAssignment Y t).val * (occurrenceAssignment S Y t i).val *
      (anchorAssignment Y (privateAnchor V t i)).val) ≤
      (3 * ((Count V : ℝ)^2 + 2)) * graphResidual S Y := by
  let A := anchorAssignment Y t
  let B := anchorAssignment Y (privateAnchor V t i)
  let P (s : Anchor V) := Y (.inl (questionVertex t (S.question i) s))
  have hc : sqNorm ((∑ s, (P s).val) - 1) ≤ graphResidual S Y :=
    clique_le_residual id _ Y (.inr (t,S.question i))
  have hab : sqNorm (A.val * B.val) ≤ graphResidual S Y := by
    apply edge_le_residual id _ Y
    rcases lt_or_gt_of_ne (privateAnchor_ne t i) with h | h
    · exact Or.inr (clique_edge S.question S.answer S.forbidden (.inl ()) _ _ h)
    · exact Or.inl (clique_edge S.question S.answer S.forbidden (.inl ()) _ _ h)
  have ho : ∀ s, s ≠ slot V i → sqNorm (A.val * (P s).val * B.val) ≤ graphResidual S Y := by
    intro s hs
    rcases slot_cases S.question (S.question i) s with hf | ⟨j,hq,hslot⟩
    · exact (right_contract _ B).trans (edge_le_residual id _ Y
        (Or.inr (filler_edge S.question S.answer S.forbidden t (S.question i) s hf)))
    · have hji : j ≠ i := by intro h; exact hs (h ▸ hslot.symm)
      have hp : privateAnchor V t i ≠ privateAnchor V t j :=
        fun h => hji ((privateAnchor_injective t h).symm)
      have hj : P s = occurrenceAssignment S Y t j := by
        simp only [P, occurrenceAssignment, occurrenceVertex, hq, hslot]
      rw [hj]
      rw [Matrix.mul_assoc]
      apply (left_contract A _).trans
      exact edge_le_residual id _ Y
        (Or.inl (occurrence_anchor_edge S.question S.answer S.forbidden t j _
          (privateAnchor_ne t i) hp))
  simpa only [A, B, P, occurrenceAssignment, occurrenceVertex, anchorAssignment,
    graphResidual, Anchor, Fintype.card_fin] using
    isolate_clique A B P (slot V i) (residual_nonneg id _ Y) hc ho hab

/-- Every occurrence approximately preserves the common anchor. -/
theorem occurrence_leakage (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (i : V) :
    sqNorm ((1 - (anchorAssignment Y t).val) * (occurrenceAssignment S Y t i).val *
      (anchorAssignment Y t).val) ≤
      (10 * (Count V : ℝ)^2 + 16) * graphResidual S Y := by
  let A := anchorAssignment Y t
  let B := anchorAssignment Y (privateAnchor V t i)
  let P := occurrenceAssignment S Y t i
  have h1 := (right_contract ((1 - A.val - B.val) * P.val) A).trans
    (anchor_support S Y t i)
  have h2 : sqNorm (B.val * P.val * A.val) ≤
      (3 * ((Count V : ℝ)^2 + 2)) * graphResidual S Y := by
    have h := private_block S Y t i
    rw [← sqNorm_transpose (B.val * P.val * A.val), transpose_mul, transpose_mul,
      A.property.1, B.property.1, P.property.1]
    simpa only [Matrix.mul_assoc] using h
  have he : (1 - A.val) * P.val * A.val =
      ((1 - A.val - B.val) * P.val) * A.val + B.val * P.val * A.val := by noncomm_ring
  change sqNorm ((1 - A.val) * P.val * A.val) ≤ _
  rw [he]
  have h := sqNorm_add_le (((1 - A.val - B.val) * P.val) * A.val)
    (B.val * P.val * A.val)
  nlinarith only [h,h1,h2]

/-- Forbidden products are individual nonnegative summands of the residual. -/
theorem forbidden_product (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (i j : V)
    (h : (i,j) ∈ S.forbidden) :
    sqNorm ((occurrenceAssignment S Y t i).val * (occurrenceAssignment S Y t j).val) ≤
      graphResidual S Y := by
  apply edge_le_residual id _ Y
  exact forbidden_edge_or S.question S.answer S.forbidden t i j h
    (fun hij => S.loopless i (hij ▸ h))

/-- The non-filler outcomes are complete inside the common anchor. -/
theorem question_completeness (S : QuestionTest Q V) {n : ℕ}
    (Y : Vertex Q V → Assignment (Fin n)) (t : Anchor V) (q : Q) :
    sqNorm ((anchorAssignment Y t).val *
      (∑ i ∈ S.occurrences q, (occurrenceAssignment S Y t i).val) -
      (anchorAssignment Y t).val) ≤
      (2 + 2 * (Count V : ℝ)^2) * graphResidual S Y := by
  let A := anchorAssignment Y t
  let P (s : Anchor V) := Y (.inl (questionVertex t q s))
  let U := (Finset.univ : Finset (Anchor V)).filter (Filler S.question q)
  let K := (Finset.univ : Finset (Anchor V)).filter (fun s => ¬ Filler S.question q s)
  have himage : (S.occurrences q).image (slot V) = K := by
    ext s
    simp only [Finset.mem_image, QuestionTest.mem_occurrences, K, Finset.mem_filter,
      Finset.mem_univ, true_and, Filler, not_not]
  have hkeep : (∑ i ∈ S.occurrences q, (occurrenceAssignment S Y t i).val) =
      ∑ s ∈ K, (P s).val := by
    rw [← himage, Finset.sum_image slot_injective.injOn]
    apply Finset.sum_congr rfl
    intro i hi
    have hq := S.mem_occurrences.mp hi
    simp only [P, occurrenceAssignment, occurrenceVertex, hq]
  have hsplit : (∑ s ∈ U, (P s).val) + (∑ s ∈ K, (P s).val) =
      ∑ s, (P s).val :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (Filler S.question q) (fun s => (P s).val)
  have he : A.val * (∑ s ∈ K, (P s).val) - A.val =
      A.val * ((∑ s, (P s).val) - 1) - ∑ s ∈ U, A.val * (P s).val := by
    rw [← hsplit]
    simp only [← Finset.mul_sum]
    noncomm_ring
  have h1 : sqNorm (A.val * ((∑ s, (P s).val) - 1)) ≤ graphResidual S Y :=
    (left_contract A _).trans (clique_le_residual id _ Y (.inr (t,q)))
  have h2 : sqNorm (∑ s ∈ U, A.val * (P s).val) ≤
      (U.card : ℝ)^2 * graphResidual S Y := by
    apply sqNorm_sum_bound
    intro s hs
    exact edge_le_residual id _ Y (Or.inr
      (filler_edge S.question S.answer S.forbidden t q s (Finset.mem_filter.mp hs).2))
  have hcard : (U.card : ℝ) ≤ Count V := by
    have hh : U.card ≤ Count V := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_le_card (Finset.filter_subset _ _) : U.card ≤
          (Finset.univ : Finset (Anchor V)).card)
    exact_mod_cast hh
  have hcard0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ Count V := Nat.cast_nonneg _
  have hsquare : (U.card : ℝ)^2 ≤ (Count V : ℝ)^2 := by nlinarith
  have h2' := h2.trans (mul_le_mul_of_nonneg_right hsquare (residual_nonneg id _ Y))
  rw [hkeep]
  change sqNorm (A.val * (∑ s ∈ K, (P s).val) - A.val) ≤ _
  rw [he]
  have h := sqNorm_sub_le (A.val * ((∑ s, (P s).val) - 1))
    (∑ s ∈ U, A.val * (P s).val)
  nlinarith only [h, h1, h2']

end Networks.Graph
