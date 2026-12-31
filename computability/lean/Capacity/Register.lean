import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sign-counting estimate in the block-distance lemma. -/

namespace Capacity.Register

open Finset
open scoped BigOperators

noncomputable section

variable {I A K : Type*} [Fintype I] [Fintype A] [Fintype K]
variable [DecidableEq I] [DecidableEq A] [DecidableEq K]

/-- The diagonal and off-diagonal repetition blocks of an invariant matrix. -/
def invariantMatrix (D F : I → I → Matrix K K ℝ) :
    Matrix (I × A × K) (I × A × K) ℝ :=
  fun (i, a, x) (j, b, y) => if a = b then D i j x y else F i j x y

/-- The repeated diagonal blocks retained by the register projection. -/
def registerMatrix (D : I → I → Matrix K K ℝ) :
    Matrix (I × A × K) (I × A × K) ℝ :=
  fun (i, a, x) (j, b, y) => if i = j ∧ a = b then D i i x y else 0

/-- The diagonal sign matrix, acting trivially on the final coordinate. -/
def signMatrix (w : I → A → ℝ) : Matrix (I × A × K) (I × A × K) ℝ :=
  Matrix.diagonal fun (i, a, _) => w i a

/-- Squared Frobenius norm without the normalization factor. -/
def frobeniusSq {L : Type*} [Fintype L] (T : Matrix L L ℝ) : ℝ :=
  ∑ p, ∑ q, T p q ^ 2

/-- Positions where two sign rows disagree at the same repetition. -/
def rowDisagreements (u v : A → ℝ) : Finset A := by
  classical
  exact univ.filter fun a => u a ≠ v a

/-- Ordered pairs with distinct repetition coordinates and distinct signs. -/
def offDisagreements (u v : A → ℝ) : Finset (A × A) := by
  classical
  exact univ.filter fun p => p.1 ≠ p.2 ∧ u p.1 ≠ v p.2

private theorem eq_pairs_card_le :
    (univ.filter fun p : A × A => p.1 = p.2).card ≤ Fintype.card A := by
  apply card_le_card_of_injOn Prod.fst (t := univ) (fun _ _ => mem_univ _)
  intro p hp q hq h
  have hp' : p.1 = p.2 := (mem_filter.mp hp).2
  have hq' : q.1 = q.2 := (mem_filter.mp hq).2
  exact Prod.ext h (hp'.symm.trans (h.trans hq'))

omit [Fintype A] [DecidableEq A] in
private theorem sum_sign_sub_sq (u v : A → ℝ)
    (hu : ∀ a, u a = 1 ∨ u a = -1) (hv : ∀ a, v a = 1 ∨ v a = -1)
    (s : Finset (A × A)) (z : ℝ) :
    (∑ p ∈ s, ((u p.1 - v p.2) * z) ^ 2) =
      4 * (↑(s.filter fun p => u p.1 ≠ v p.2).card : ℝ) * z ^ 2 := by
  classical
  calc
    _ = ∑ p ∈ s, if u p.1 ≠ v p.2 then 4 * z ^ 2 else 0 := by
      apply sum_congr rfl
      intro p _
      rcases hu p.1 with h | h <;> rcases hv p.2 with h' | h' <;>
        rw [h, h'] <;> norm_num <;> ring
    _ = _ := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      ring

private theorem pair_estimate (u v : A → ℝ)
    (hu : ∀ a, u a = 1 ∨ u a = -1) (hv : ∀ a, v a = 1 ∨ v a = -1)
    (d f : ℝ) (keep : Prop) [Decidable keep]
    (hd : ¬keep → Fintype.card A ≤ 4 * (rowDisagreements u v).card)
    (hf : Fintype.card A * Fintype.card A ≤ 4 * (offDisagreements u v).card) :
    (∑ p : A × A, ((if p.1 = p.2 then d else f) -
      (if keep ∧ p.1 = p.2 then d else 0)) ^ 2) ≤
    ∑ p : A × A, ((u p.1 - v p.2) * (if p.1 = p.2 then d else f)) ^ 2 := by
  classical
  simp only [← sum_filter_add_sum_filter_not univ (fun p : A × A => p.1 = p.2)]
  apply add_le_add
  · have h_rhs :
        (∑ p ∈ univ.filter (fun p : A × A => p.1 = p.2),
            ((u p.1 - v p.2) * (if p.1 = p.2 then d else f)) ^ 2) =
        ∑ p ∈ univ.filter (fun p : A × A => p.1 = p.2), ((u p.1 - v p.2) * d) ^ 2 := by
      apply sum_congr rfl
      intro p hp
      rw [ite_eq_left (mem_filter.mp hp).2]
    rw [h_rhs, sum_sign_sub_sq u v hu hv]
    by_cases h : keep
    · have h_zero :
          (∑ p ∈ univ.filter (fun p : A × A => p.1 = p.2),
            ((if p.1 = p.2 then d else f) - (if keep ∧ p.1 = p.2 then d else 0)) ^ 2) =
          0 := by
        apply sum_eq_zero
        intro p hp
        simp [h, (mem_filter.mp hp).2]
      rw [h_zero]
      positivity
    · have h_lhs :
          (∑ p ∈ univ.filter (fun p : A × A => p.1 = p.2),
            ((if p.1 = p.2 then d else f) - (if keep ∧ p.1 = p.2 then d else 0)) ^ 2) =
          ∑ _p ∈ univ.filter (fun p : A × A => p.1 = p.2), d ^ 2 := by
        apply sum_congr rfl
        intro p hp
        simp [(mem_filter.mp hp).2, h]
      have h_dis :
          (rowDisagreements u v).card ≤
            ((univ.filter (fun p : A × A => p.1 = p.2)).filter
              (fun p => u p.1 ≠ v p.2)).card := by
        apply card_le_card_of_injOn (fun a => (a, a))
        · intro a ha
          simpa [rowDisagreements] using ha
        · intro a _ b _ hab
          exact congrArg Prod.fst hab
      rw [h_lhs, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
      exact_mod_cast eq_pairs_card_le.trans ((hd h).trans (Nat.mul_le_mul_left 4 h_dis))
  · have h_lhs :
        (∑ p ∈ univ.filter (fun p : A × A => ¬p.1 = p.2),
          ((if p.1 = p.2 then d else f) - (if keep ∧ p.1 = p.2 then d else 0)) ^ 2) =
        ∑ _p ∈ univ.filter (fun p : A × A => ¬p.1 = p.2), f ^ 2 := by
      apply sum_congr rfl
      intro p hp
      simp [(mem_filter.mp hp).2]
    have h_rhs :
        (∑ p ∈ univ.filter (fun p : A × A => ¬p.1 = p.2),
          ((u p.1 - v p.2) * (if p.1 = p.2 then d else f)) ^ 2) =
        ∑ p ∈ univ.filter (fun p : A × A => ¬p.1 = p.2), ((u p.1 - v p.2) * f) ^ 2 := by
      apply sum_congr rfl
      intro p hp
      rw [ite_eq_right (mem_filter.mp hp).2]
    rw [h_lhs, sum_const, nsmul_eq_mul, h_rhs, sum_sign_sub_sq u v hu hv]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg f)
    have h_card : (univ.filter fun p : A × A => p.1 ≠ p.2).card ≤
        Fintype.card A * Fintype.card A := by
      rw [← Fintype.card_prod]
      exact card_le_card (filter_subset (fun p : A × A => p.1 ≠ p.2) univ)
    exact_mod_cast h_card.trans (by simpa [offDisagreements, filter_filter, and_comm] using hf)

omit [DecidableEq I] [DecidableEq A] [DecidableEq K] in
private theorem frobeniusSq_grouped (T : Matrix (I × A × K) (I × A × K) ℝ) :
    frobeniusSq T = ∑ i : I, ∑ j : I, ∑ x : K, ∑ y : K, ∑ p : A × A,
      T (i, p.1, x) (j, p.2, y) ^ 2 := by
  simp only [frobeniusSq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ a : A, ∑ j : I, ∑ x : K, ∑ b : A, ∑ y : K, T (i, a, x) (j, b, y) ^ 2 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j : I, ∑ a : A, ∑ x : K, ∑ b : A, ∑ y : K, T (i, a, x) (j, b, y) ^ 2 :=
      sum_comm
    _ = ∑ j : I, ∑ x : K, ∑ a : A, ∑ b : A, ∑ y : K, T (i, a, x) (j, b, y) ^ 2 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j : I, ∑ x : K, ∑ a : A, ∑ y : K, ∑ b : A, T (i, a, x) (j, b, y) ^ 2 :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- For an invariant matrix, the squared distance to the retained register blocks
is bounded by the squared Frobenius norm of the sign commutator. -/
theorem invariant_register_distance (D F : I → I → Matrix K K ℝ) (w : I → A → ℝ)
    (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (hd : ∀ i j, i ≠ j → Fintype.card A ≤ 4 * (rowDisagreements (w i) (w j)).card)
    (hf : ∀ i j, Fintype.card A * Fintype.card A ≤
      4 * (offDisagreements (w i) (w j)).card) :
    frobeniusSq (invariantMatrix (A := A) D F - registerMatrix D) ≤
      frobeniusSq (signMatrix w * invariantMatrix D F - invariantMatrix D F * signMatrix w) := by
  rw [frobeniusSq_grouped, frobeniusSq_grouped]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp only [Matrix.sub_apply, signMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    invariantMatrix, registerMatrix]
  have h_eq (p : A × A) :
      (if i = j ∧ p.1 = p.2 then D i i x y else 0) =
      (if i = j ∧ p.1 = p.2 then D i j x y else 0) := by
    split <;> rename_i h
    · rw [h.1]
    · rfl
  simp only [h_eq]
  refine (pair_estimate (w i) (w j) (hw i) (hw j) (D i j x y) (F i j x y) (i = j)
    (hd i j) (hf i j)).trans_eq ?_
  apply sum_congr rfl
  intro p _
  ring


/-- The number of negative signs in a row. -/
def negativeSigns (u : A → ℝ) : Finset A := univ.filter fun a => u a = -1

/-- Equal negative counts between a quarter and a half give the off-diagonal
separation used for the padded Walsh rows, when there are at least eight repetitions. -/
theorem offDisagreements_of_negative_fraction (u v : A → ℝ)
    (hu : ∀ a, u a = 1 ∨ u a = -1) (hv : ∀ a, v a = 1 ∨ v a = -1)
    (hr : 8 ≤ Fintype.card A) (he : (negativeSigns v).card = (negativeSigns u).card)
    (hlo : Fintype.card A ≤ 4 * (negativeSigns u).card)
    (hhi : 2 * (negativeSigns u).card ≤ Fintype.card A) :
    Fintype.card A * Fintype.card A ≤ 4 * (offDisagreements u v).card := by
  classical
  let all : Finset (A × A) := univ.filter fun p => u p.1 ≠ v p.2
  let up : Finset A := univ.filter fun a => u a ≠ -1
  let vp : Finset A := univ.filter fun a => v a ≠ -1
  have h_all :
      all.card = (negativeSigns u).card * vp.card + up.card * (negativeSigns v).card := by
    have h_eq : all = univ.filter fun p : A × A => (u p.1 = -1) = (v p.2 ≠ -1) := by
      ext p
      simp only [all, mem_filter, mem_univ, true_and]
      rcases hu p.1 with h | h <;> rcases hv p.2 with h' | h' <;>
        rw [h, h'] <;> norm_num
    rw [h_eq, ← univ_product_univ]
    simpa [negativeSigns, up, vp] using
      filter_product_card (univ : Finset A) (univ : Finset A)
        (fun a => u a = -1) (fun a => v a ≠ -1)
  have h_up : (negativeSigns u).card + up.card = Fintype.card A :=
    card_filter_add_card_filter_not (s := univ) (fun a => u a = -1)
  have h_vp : (negativeSigns v).card + vp.card = Fintype.card A :=
    card_filter_add_card_filter_not (s := univ) (fun a => v a = -1)
  have h_cut : all.card ≤ Fintype.card A + (offDisagreements u v).card := by
    have h_diag : (all.filter fun p => p.1 = p.2).card ≤ Fintype.card A :=
      (card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩).trans
        eq_pairs_card_le
    have h_off : all.filter (fun p => p.1 ≠ p.2) = offDisagreements u v := by
      simp only [all, offDisagreements, filter_filter, and_comm]
    rw [← card_filter_add_card_filter_not (s := all) (fun p => p.1 = p.2), h_off]
    exact Nat.add_le_add_right h_diag _
  let r : ℝ := Fintype.card A
  let n : ℝ := (negativeSigns u).card
  have h_pos_u : (up.card : ℝ) = r - n := by
    have h : n + (up.card : ℝ) = r := by
      dsimp only [n, r]
      exact_mod_cast h_up
    linarith
  have h_pos_v : (vp.card : ℝ) = r - n := by
    rw [he] at h_vp
    have h : n + (vp.card : ℝ) = r := by
      dsimp only [n, r]
      exact_mod_cast h_vp
    linarith
  rw [he] at h_all
  have h_total : (all.card : ℝ) = 2 * n * (r - n) := by
    have h : (all.card : ℝ) = n * (vp.card : ℝ) + (up.card : ℝ) * n := by
      dsimp only [n]
      exact_mod_cast h_all
    rw [h_pos_u, h_pos_v] at h
    linarith
  have hr' : 8 ≤ r := by
    dsimp only [r]
    exact_mod_cast hr
  have hlo' : r ≤ 4 * n := by
    dsimp only [n, r]
    exact_mod_cast hlo
  have hhi' : 2 * n ≤ r := by
    dsimp only [n, r]
    exact_mod_cast hhi
  have h_cut' : (all.card : ℝ) ≤ r + ((offDisagreements u v).card : ℝ) := by
    dsimp only [r]
    exact_mod_cast h_cut
  have h_cross := mul_nonneg (show 0 ≤ 4 * n - r by linarith)
    (show 0 ≤ 3 * r - 4 * n by linarith)
  have h_count : 3 * r ^ 2 ≤ 8 * (all.card : ℝ) := by
    rw [h_total]
    nlinarith only [h_cross]
  have h_trim := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 8 by linarith)
  have h_bound : r * r ≤ 4 * ((offDisagreements u v).card : ℝ) := by
    nlinarith only [h_count, h_cut', h_trim]
  dsimp only [r] at h_bound
  exact_mod_cast h_bound

end

end Capacity.Register
