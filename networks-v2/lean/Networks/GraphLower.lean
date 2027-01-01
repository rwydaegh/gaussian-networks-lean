import Networks.GraphInput
import Networks.GraphLayout
import Networks.GraphFillers
import Networks.CoreLower
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
Exact lower witnesses for the disjoint-clique graph.  The construction uses
block diagonal projections; all private complements occupy different anchors.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Networks.Graph

open Expansion.Projection
open scoped Matrix BigOperators

section Blocks

variable {n T : Type} [Fintype n] [Fintype T] [DecidableEq n] [DecidableEq T]

def zeroAssignment : Assignment n := ⟨0, by simp [Capacity.Edge.IsProjection]⟩

def oneAssignment : Assignment n := ⟨1, by simp [Capacity.Edge.IsProjection]⟩

def complement (P : Assignment n) : Assignment n :=
  ⟨1 - P.val, Capacity.Edge.complement_projection P.val P.property⟩

/-- The order of coordinates agrees with `Matrix.blockDiagonal`. -/
def blocks (P : T → Assignment n) : Assignment (n × T) :=
  ⟨Matrix.blockDiagonal (fun t => (P t).val), by
    constructor
    · simp only [Matrix.blockDiagonal_transpose]
      congr 1
      funext t
      exact (P t).property.1
    · rw [← Matrix.blockDiagonal_mul]
      congr 1
      funext t
      exact (P t).property.2⟩

theorem blocks_mul (P Q : T → Assignment n)
    (hz : ∀ t, (P t).val * (Q t).val = 0) :
    (blocks P).val * (blocks Q).val = 0 := by
  change Matrix.blockDiagonal (fun t => (P t).val) *
    Matrix.blockDiagonal (fun t => (Q t).val) = 0
  rw [← Matrix.blockDiagonal_mul]
  simp only [hz]
  exact Matrix.blockDiagonal_zero

theorem blocks_overlap (P Q : T → Assignment n)
    (hz : ∀ t, (P t).val * (Q t).val = 0) :
    overlap (blocks P) (blocks Q) = 0 := by
  rw [overlap, blocks_mul P Q hz]
  simp [Capacity.Edge.tau]

theorem rank_blocks (P : T → Assignment n) :
    rank (blocks P) = (∑ t, rank (P t)) / Fintype.card T := by
  simp only [rank, blocks, Capacity.Edge.tau, Matrix.trace_blockDiagonal,
    Fintype.card_prod, Nat.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [div_div]

/-- Put one projection in one anchor block. -/
def supported (t : T) (P : Assignment n) : Assignment (n × T) :=
  blocks fun s => if s = t then P else zeroAssignment

theorem rank_supported (t : T) (P : Assignment n) :
    rank (supported t P) = rank P / Fintype.card T := by
  rw [supported, rank_blocks]
  congr 1
  rw [Finset.sum_eq_single t]
  · simp
  · intro s hs hst
    simp [hst, zeroAssignment, rank, Capacity.Edge.tau]
  · simp

def transport {m : Type} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (P : Assignment n) : Assignment m :=
  ⟨Matrix.reindex e e P.val, by
    constructor
    · ext i j
      exact congrFun (congrFun P.property.1 (e.symm i)) (e.symm j)
    · simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using
        congrArg (Matrix.reindex e e) P.property.2⟩

theorem rank_transport {m : Type} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (P : Assignment n) : rank (transport e P) = rank P := by
  unfold rank Capacity.Edge.tau
  rw [Fintype.card_congr e]
  congr 1
  change (∑ i : m, P.val (e.symm i) (e.symm i)) = ∑ i : n, P.val i i
  exact Equiv.sum_comp e.symm (fun i => P.val i i)

theorem overlap_transport {m : Type} [Fintype m] [DecidableEq m]
    (e : n ≃ m) (P Q : Assignment n) :
    overlap (transport e P) (transport e Q) = overlap P Q := by
  unfold overlap Capacity.Edge.tau
  rw [Fintype.card_congr e]
  congr 1
  change Matrix.trace (Matrix.reindex e e P.val * Matrix.reindex e e Q.val) = _
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  change (∑ i : m, (P.val * Q.val) (e.symm i) (e.symm i)) =
    ∑ i : n, (P.val * Q.val) i i
  exact Equiv.sum_comp e.symm (fun i => (P.val * Q.val) i i)

end Blocks

section LocalBlocks

variable {Q V : Type} [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The common block sits at `t`; the other blocks have occurrence labels. -/
def distribute (t : Fin (Fintype.card V + 1)) (C : Assignment n)
    (D : V → Assignment n) : Fin (Fintype.card V + 1) → Assignment n :=
  Fin.insertNth t C (fun k => D ((Fintype.equivFin V).symm k))

@[simp] theorem distribute_common (t : Fin (Fintype.card V + 1))
    (C : Assignment n) (D : V → Assignment n) : distribute t C D t = C := by
  simp [distribute]

@[simp] theorem distribute_private (t : Fin (Fintype.card V + 1))
    (C : Assignment n) (D : V → Assignment n) (i : V) :
    distribute t C D (t.succAbove (Fintype.equivFin V i)) = D i := by
  simp [distribute]

theorem sum_rank_distribute (t : Fin (Fintype.card V + 1))
    (C : Assignment n) (D : V → Assignment n) :
    (∑ a, rank (distribute t C D a)) = rank C + ∑ i, rank (D i) := by
  rw [Fin.sum_univ_succAbove _ t]
  simp only [distribute, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  rw [Equiv.sum_comp (Fintype.equivFin V).symm (fun i => rank (D i))]

def regularBlocks (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) (i : V) :
    Fin (Fintype.card V + 1) → Assignment n :=
  distribute t (if q i = c then F i else zeroAssignment)
    (fun j => if j = i then
      (if q i = c then complement (F i) else oneAssignment) else zeroAssignment)

def fillerBlocks (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) :
    Fin (Fintype.card V + 1) → Assignment n :=
  distribute t zeroAssignment (fun i => if q i = c then F i else zeroAssignment)

/-- Every slot, including unused outcome slots and the last filler. -/
def questionBlocks (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) :
    Fin (Fintype.card V + 1) → Fin (Fintype.card V + 1) → Assignment n :=
  Fin.insertNth (Fin.last (Fintype.card V)) (fillerBlocks q F t c)
    (fun k => regularBlocks q F t c ((Fintype.equivFin V).symm k))

@[simp] theorem questionBlocks_last (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) :
    questionBlocks q F t c (Fin.last _) = fillerBlocks q F t c := by
  simp [questionBlocks]

@[simp] theorem questionBlocks_slot (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) (i : V) :
    questionBlocks q F t c (Fintype.equivFin V i).castSucc =
      regularBlocks q F t c i := by
  simp [questionBlocks, ← Fin.succAbove_last]

theorem distribute_mul_zero (t : Fin (Fintype.card V + 1))
    (C C' : Assignment n) (D D' : V → Assignment n)
    (hC : C.val * C'.val = 0) (hD : ∀ i, (D i).val * (D' i).val = 0)
    (a : Fin (Fintype.card V + 1)) :
    (distribute t C D a).val * (distribute t C' D' a).val = 0 := by
  rcases Fin.eq_self_or_eq_succAbove t a with rfl | ⟨k, rfl⟩
  · simpa only [distribute_common] using hC
  · simpa only [distribute, Fin.insertNth_apply_succAbove] using
      hD ((Fintype.equivFin V).symm k)

theorem regularBlocks_pairwise (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q)
    (hF : ∀ i j, i ≠ j → q i = c → q j = c → (F i).val * (F j).val = 0)
    (i j : V) (hij : i ≠ j) (a : Fin (Fintype.card V + 1)) :
    (regularBlocks q F t c i a).val * (regularBlocks q F t c j a).val = 0 := by
  unfold regularBlocks
  apply distribute_mul_zero
  · by_cases hi : q i = c <;> by_cases hj : q j = c
    · simpa only [hi, hj, ↓reduceIte] using hF i j hij hi hj
    all_goals simp [hi, hj, zeroAssignment]
  · intro k
    by_cases hki : k = i
    · subst k
      simp [hij, zeroAssignment]
    · simp [hki, zeroAssignment]

theorem regularBlocks_filler (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) (i : V)
    (a : Fin (Fintype.card V + 1)) :
    (regularBlocks q F t c i a).val * (fillerBlocks q F t c a).val = 0 := by
  unfold regularBlocks fillerBlocks
  apply distribute_mul_zero
  · simp [zeroAssignment]
  · intro k
    by_cases hki : k = i
    · subst k
      by_cases hi : q i = c
      · simp [hi, complement, Matrix.sub_mul, (F i).property.2]
      · simp [hi, zeroAssignment]
    · simp [hki, zeroAssignment]

variable [Nonempty n]

@[simp] theorem rank_zeroAssignment : rank (zeroAssignment : Assignment n) = 0 := by
  simp [zeroAssignment, rank, Capacity.Edge.tau]

@[simp] theorem rank_oneAssignment : rank (oneAssignment : Assignment n) = 1 := by
  simp [oneAssignment, rank, Capacity.Edge.tau, Fintype.card_ne_zero]

@[simp] theorem rank_complement (P : Assignment n) :
    rank (complement P) = 1 - rank P := by
  simp [complement, rank, Capacity.Edge.tau, Matrix.trace_sub, sub_div,
    Fintype.card_ne_zero]

theorem sum_rank_regularBlocks (q : V → Q) (F : V → Assignment n)
    (t : Fin (Fintype.card V + 1)) (c : Q) (i : V) :
    (∑ a, rank (regularBlocks q F t c i a)) = 1 := by
  rw [regularBlocks, sum_rank_distribute]
  by_cases h : q i = c <;> simp only [h, ↓reduceIte]
  all_goals simp only [apply_ite rank, rank_zeroAssignment]
  all_goals simp

theorem sum_rank_fillerBlocks (S : QuestionTest Q V) (F : V → Assignment n)
    (hc : ∀ c, ∑ i ∈ S.occurrences c, (F i).val = 1)
    (t : Fin (Fintype.card V + 1)) (c : Q) :
    (∑ a, rank (fillerBlocks S.question F t c a)) = 1 := by
  classical
  rw [fillerBlocks, sum_rank_distribute]
  simp only [rank_zeroAssignment, zero_add]
  have he : (∑ i, if S.question i = c then (F i).val else 0) = 1 := by
    calc
      _ = ∑ i ∈ S.occurrences c, (F i).val := by
        rw [QuestionTest.occurrences, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : S.question i = c <;> simp [h]
      _ = 1 := hc c
  have ht := congrArg (fun M : Matrix n n ℝ => M.trace / Fintype.card n) he
  have hmap (i : V) :
      rank (if S.question i = c then F i else zeroAssignment) =
        (if S.question i = c then (F i).val else 0).trace / Fintype.card n := by
    split_ifs <;> simp [rank, Capacity.Edge.tau, zeroAssignment]
  simp only [hmap]
  simpa [Matrix.trace_sum, Finset.sum_div, Fintype.card_ne_zero] using ht

theorem product_reverse (P Q : Assignment n) (h : P.val * Q.val = 0) :
    Q.val * P.val = 0 := by
  have ht := congrArg Matrix.transpose h
  simpa only [Matrix.transpose_mul, P.property.1, Q.property.1, Matrix.transpose_zero] using ht

theorem exact_within_zero (S : QuestionTest Q V) (F : V → Assignment n)
    (hz : ∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0)
    (c : Q) (i j : V) (hne : i ≠ j) (hi : S.question i = c) (hj : S.question j = c) :
    (F i).val * (F j).val = 0 := by
  rcases S.within i j (hi.trans hj.symm) hne with h | h
  · exact GraphFillers.product_zero_of_overlap _ _ (hz (i,j) h)
  · exact product_reverse _ _ (GraphFillers.product_zero_of_overlap _ _ (hz (j,i) h))

theorem questionBlocks_pairwise (S : QuestionTest Q V) (F : V → Assignment n)
    (hz : ∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0)
    (t : Fin (Fintype.card V + 1)) (c : Q)
    (s r : Fin (Fintype.card V + 1)) (hne : s ≠ r) (a : Fin (Fintype.card V + 1)) :
    (questionBlocks S.question F t c s a).val *
      (questionBlocks S.question F t c r a).val = 0 := by
  cases s using Fin.lastCases with
  | last =>
    cases r using Fin.lastCases with
    | last => exact (hne rfl).elim
    | cast l =>
      obtain ⟨j,rfl⟩ := (Fintype.equivFin V).surjective l
      simp only [questionBlocks_last, questionBlocks_slot]
      exact product_reverse _ _ (regularBlocks_filler S.question F t c j a)
  | cast k =>
    obtain ⟨i,rfl⟩ := (Fintype.equivFin V).surjective k
    cases r using Fin.lastCases with
    | last =>
      simp only [questionBlocks_last, questionBlocks_slot]
      exact regularBlocks_filler S.question F t c i a
    | cast l =>
      obtain ⟨j,rfl⟩ := (Fintype.equivFin V).surjective l
      simp only [questionBlocks_slot]
      apply regularBlocks_pairwise _ _ _ _ (exact_within_zero S F hz c) i j
      intro he
      subst j
      exact hne rfl

end LocalBlocks

section Witness

variable {Q V : Type} [Fintype Q] [Fintype V] [DecidableEq Q] [DecidableEq V]
variable {n : Type} [Fintype n] [DecidableEq n]

def oldBlocks (q : V → Q) (F : V → Assignment n) :
    Old Q V → Anchor V → Assignment n
  | (.inl (),s) => fun a => if a = s then oneAssignment else zeroAssignment
  | (.inr (t,c),s) => questionBlocks q F t c s

def witnessBlocks (S : QuestionTest Q V) (F : V → Assignment n) :
    Vertex Q V → Anchor V → Assignment n
  | .inl x => oldBlocks S.question F x
  | .inr t => fun a => if a = t then F S.answer else zeroAssignment

def exactAssignment (S : QuestionTest Q V) (F : V → Assignment n)
    (x : Vertex Q V) : Assignment (n × Anchor V) := blocks (witnessBlocks S F x)

theorem rank_oldBlocks [Nonempty n] (S : QuestionTest Q V) (F : V → Assignment n)
    (hc : ∀ c, ∑ i ∈ S.occurrences c, (F i).val = 1) (x : Old Q V) :
    (∑ a, rank (oldBlocks S.question F x a)) = 1 := by
  rcases x with ⟨j,s⟩
  rcases j with ⟨⟩ | ⟨t,c⟩
  · simp only [oldBlocks, apply_ite rank, rank_oneAssignment, rank_zeroAssignment]
    simp
  · change (∑ a, rank (questionBlocks S.question F t c s a)) = 1
    refine Fin.lastCases ?_ (fun k => ?_) s
    · rw [questionBlocks_last]
      exact sum_rank_fillerBlocks S F hc t c
    · obtain ⟨i,rfl⟩ := (Fintype.equivFin V).surjective k
      rw [questionBlocks_slot]
      exact sum_rank_regularBlocks S.question F t c i

theorem rank_exact_old [Nonempty n] (S : QuestionTest Q V) (F : V → Assignment n)
    (hc : ∀ c, ∑ i ∈ S.occurrences c, (F i).val = 1) (x : Old Q V) :
    rank (exactAssignment S F (.inl x)) = 1 / Fintype.card (Anchor V) := by
  change rank (blocks (oldBlocks S.question F x)) = _
  rw [rank_blocks, rank_oldBlocks S F hc]

theorem rank_exact_readout (S : QuestionTest Q V) (F : V → Assignment n)
    (t : Anchor V) : rank (exactAssignment S F (.inr t)) =
    rank (F S.answer) / Fintype.card (Anchor V) := rank_supported t _

variable [Nonempty n]

theorem oldBlocks_clique_zero (S : QuestionTest Q V) (F : V → Assignment n)
    (hz : ∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0)
    (j : Clique Q V) (s r : Anchor V) (hne : s ≠ r) (a : Anchor V) :
    (oldBlocks S.question F (j,s) a).val * (oldBlocks S.question F (j,r) a).val = 0 := by
  rcases j with ⟨⟩ | ⟨t,c⟩
  · by_cases has : a = s <;> by_cases har : a = r
    · exact (hne (has.symm.trans har)).elim
    all_goals simp [oldBlocks, has, har, hne, Ne.symm hne, zeroAssignment]
  · exact questionBlocks_pairwise S F hz t c s r hne a

theorem forbiddenBlocks_zero (q : V → Q) (F : V → Assignment n)
    (t : Anchor V) (i j : V) (hne : i ≠ j)
    (hF : (F i).val * (F j).val = 0) (a : Anchor V) :
    (oldBlocks q F (occurrenceVertex q t i) a).val *
      (oldBlocks q F (occurrenceVertex q t j) a).val = 0 := by
  simp only [occurrenceVertex, questionVertex, oldBlocks, slot, questionBlocks_slot,
    regularBlocks, ↓reduceIte]
  apply distribute_mul_zero
  · exact hF
  · intro k
    by_cases hki : k = i
    · subst k
      simp [hne, zeroAssignment]
    · simp [hki, zeroAssignment]

theorem readoutAnswerBlocks_zero (S : QuestionTest Q V) (F : V → Assignment n)
    (hz : ∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0)
    (t : Anchor V) (s : Anchor V) (hne : s ≠ slot V S.answer) (a : Anchor V) :
    (oldBlocks S.question F (questionVertex t (S.question S.answer) s) a).val *
      (if a = t then (F S.answer).val else 0) = 0 := by
  by_cases hat : a = t
  · subst a
    simp only [↓reduceIte]
    cases s using Fin.lastCases with
    | last => simp [questionVertex, oldBlocks, fillerBlocks, zeroAssignment]
    | cast k =>
      obtain ⟨i,rfl⟩ := (Fintype.equivFin V).surjective k
      simp only [questionVertex, oldBlocks, questionBlocks_slot, regularBlocks,
        distribute_common]
      by_cases hi : S.question i = S.question S.answer
      · simp only [hi, ↓reduceIte]
        apply exact_within_zero S F hz (S.question S.answer) i S.answer _ hi rfl
        intro he
        subst i
        exact hne rfl
      · simp [hi, zeroAssignment]
  · simp [hat]

theorem fillerBlocks_common_zero (q : V → Q) (F : V → Assignment n)
    (t : Anchor V) (c : Q) (s : Anchor V) (hf : Filler q c s) :
    oldBlocks q F (questionVertex t c s) t = zeroAssignment := by
  cases s using Fin.lastCases with
  | last => simp [questionVertex, oldBlocks, fillerBlocks]
  | cast k =>
    obtain ⟨i,rfl⟩ := (Fintype.equivFin V).surjective k
    simp only [questionVertex, oldBlocks, questionBlocks_slot, regularBlocks,
      distribute_common]
    have hi : q i ≠ c := fun he => hf ⟨i,he,rfl⟩
    simp [hi]

theorem occurrenceBlocks_off (q : V → Q) (F : V → Assignment n)
    (t : Anchor V) (i : V) (a : Anchor V) (hat : a ≠ t)
    (hap : a ≠ privateAnchor V t i) :
    oldBlocks q F (occurrenceVertex q t i) a = zeroAssignment := by
  simp only [occurrenceVertex, questionVertex, oldBlocks, slot, questionBlocks_slot,
    regularBlocks, ↓reduceIte]
  rcases Fin.eq_self_or_eq_succAbove t a with h | ⟨k,rfl⟩
  · exact (hat h).elim
  · obtain ⟨j,rfl⟩ := (Fintype.equivFin V).surjective k
    rw [distribute_private]
    have hji : j ≠ i := fun h => hap (by subst j; rfl)
    simp [hji]

theorem exact_edges_zero (S : QuestionTest Q V) (F : V → Assignment n)
    (hz : ∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0) :
    ∀ e ∈ edges S.question S.answer S.forbidden,
      overlap (exactAssignment S F e.1) (exactAssignment S F e.2) = 0 := by
  rintro ⟨x,y⟩ he
  apply blocks_overlap
  intro a
  obtain ⟨hne,hr⟩ := (mem_edges _ _ _ _ _).mp he
  rcases hr with h | h | h | h | h | h
  · obtain ⟨j,s,r,hs,rfl,rfl⟩ := h
    exact oldBlocks_clique_zero S F hz j s r hs.ne a
  · obtain ⟨t,c,s,hf,rfl,rfl⟩ := h
    change (oldBlocks S.question F (questionVertex t c s) a).val *
      (if a = t then oneAssignment else zeroAssignment).val = 0
    by_cases hat : a = t
    · subst a
      rw [fillerBlocks_common_zero _ _ _ _ _ hf]
      simp [zeroAssignment]
    · simp [hat, zeroAssignment]
  · obtain ⟨t,i,b,hbt,hbp,rfl,rfl⟩ := h
    change (oldBlocks S.question F (occurrenceVertex S.question t i) a).val *
      (if a = b then oneAssignment else zeroAssignment).val = 0
    by_cases hab : a = b
    · subst a
      rw [occurrenceBlocks_off _ _ _ _ _ hbt hbp]
      simp [zeroAssignment]
    · simp [hab, zeroAssignment]
  · obtain ⟨t,i,j,hE,hs,rfl,rfl⟩ := h
    apply forbiddenBlocks_zero S.question F t i j
    · intro hij
      subst j
      exact hs.false
    · rcases hE with hE | hE
      · exact GraphFillers.product_zero_of_overlap _ _ (hz (i,j) hE)
      · exact product_reverse _ _ (GraphFillers.product_zero_of_overlap _ _ (hz (j,i) hE))
  · obtain ⟨t,b,hbt,rfl,rfl⟩ := h
    change (if a = b then oneAssignment else zeroAssignment).val *
      (if a = t then F S.answer else zeroAssignment).val = 0
    by_cases hab : a = b <;> by_cases hat : a = t
    · exact (hbt (hab.symm.trans hat)).elim
    all_goals simp [hab,hat,hbt,Ne.symm hbt,zeroAssignment]
  · obtain ⟨t,s,hs,rfl,rfl⟩ := h
    change (oldBlocks S.question F (questionVertex t (S.question S.answer) s) a).val *
      (if a = t then F S.answer else zeroAssignment).val = 0
    by_cases hat : a = t
    · simpa only [hat, ↓reduceIte] using readoutAnswerBlocks_zero S F hz t s hs t
    · simp [hat,zeroAssignment]

end Witness

/-- Reindex an exact finite lift and pass to its affirmative limit. -/
theorem approaches_of_exact_lifts
    {Q V : Type} [Fintype Q] [Fintype V] (S : QuestionTest Q V)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (ha : S.ExactApproaches u)
    (hlift : ∀ (h : ℕ), 0 < h → ∀ F : V → Assignment (Fin h),
      (∀ c, ∑ i ∈ S.occurrences c, (F i).val = 1) →
      (∀ e ∈ S.forbidden, overlap (F e.1) (F e.2) = 0) →
      ∃ Y : Vertex Q V → Assignment (Fin h × Anchor V),
        (∀ x, rank (Y (.inl x)) = 1 / Fintype.card (Anchor V)) ∧
        (∀ t, rank (Y (.inr t)) = rank (F S.answer) / Fintype.card (Anchor V)) ∧
        (∀ e ∈ edges S.question S.answer S.forbidden, overlap (Y e.1) (Y e.2) = 0)) :
    CoreScore.Approaches (layout S.question S.answer S.forbidden) u := by
  classical
  intro ε hε
  let δ := min ε (min u (1-u))
  have hδ : 0 < δ := lt_min hε (lt_min hu (sub_pos.mpr hu1))
  obtain ⟨h,hh,F,hc,hz,hclose⟩ := ha δ hδ
  let v := rank (F S.answer)
  have hcε : |v-u| < ε := hclose.trans_le (min_le_left _ _)
  have hcu : |v-u| < u := hclose.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hc1 : |v-u| < 1-u := hclose.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hv : 0 < v := by have := (abs_lt.mp hcu).1; linarith
  have hv1 : v < 1 := by have := (abs_lt.mp hc1).2; linarith
  obtain ⟨Y,hy,hr,hzY⟩ := hlift h hh F hc hz
  let : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  let e := Fintype.equivFin (Fin h × Anchor V)
  refine ⟨v,hv,hv1,hcε,Fintype.card (Fin h × Anchor V),Fintype.card_pos,
    fun x => transport e (Y x), ?_, ?_, ?_⟩
  · intro x
    rw [rank_transport]
    exact hy x
  · intro t
    rw [rank_transport]
    exact hr t
  · intro edge hedge
    rw [overlap_transport]
    exact hzY edge hedge

/-- Exact question witnesses give exact witnesses on this fixed graph. -/
theorem approaches {Q V : Type} [Fintype Q] [Fintype V]
    (S : QuestionTest Q V) {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (ha : S.ExactApproaches u) :
    CoreScore.Approaches (layout S.question S.answer S.forbidden) u := by
  classical
  apply approaches_of_exact_lifts S hu hu1 ha
  intro h hh F hc hz
  let : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  exact ⟨exactAssignment S F, rank_exact_old S F hc,
    rank_exact_readout S F, exact_edges_zero S F hz⟩

end Networks.Graph
