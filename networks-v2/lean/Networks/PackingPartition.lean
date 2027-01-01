import Networks.PackingRepair
import Networks.PackingLocal

/-! Simultaneous repair of the answer projections over all copies of a question. -/

noncomputable section

namespace Networks.Packing

open Expansion.Projection Capacity.Edge GraphUpper

namespace Partition

variable {n : ℕ}

/-- Distinct copies are controlled by the product of their anchors. -/
private theorem across (A B X Y : Assignment (Fin n)) (hx : X.val * A.val = X.val)
    (hy : B.val * Y.val = Y.val) :
    sqNorm (X.val * Y.val) ≤ sqNorm (A.val * B.val) := by
  have he : X.val * (A.val * B.val) * Y.val = X.val * Y.val := by
    rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy]
  rw [← he]
  exact (right_contract _ Y).trans (left_contract X _)

/-- Within one copy, compare to the answer projections on opposite sides. -/
private theorem within (A P Q X Y : Assignment (Fin n)) {d e : ℝ}
    (hx : sqNorm (X.val - A.val * P.val) ≤ e)
    (hy : sqNorm (Y.val - Q.val * A.val) ≤ e)
    (hpq : sqNorm (P.val * Q.val) ≤ d) :
    sqNorm (X.val * Y.val) ≤ 3 * (e + e + d) := by
  have h₁ := (right_contract (X.val - A.val * P.val) Y).trans hx
  have h₂ := (left_contract A (P.val * (Y.val - Q.val * A.val))).trans
    ((left_contract P _).trans hy)
  have h₃ := (right_contract (A.val * (P.val * Q.val)) A).trans
    ((left_contract A _).trans hpq)
  have he : X.val * Y.val = (X.val - A.val * P.val) * Y.val +
      A.val * (P.val * (Y.val - Q.val * A.val)) + A.val * (P.val * Q.val) * A.val := by
    noncomm_ring
  rw [he]
  exact (sqNorm_three_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (by norm_num))

variable {T B : Type} [Fintype T] [Fintype B]

/-- The sum has three errors. They come from rounding the compressed answers,
discarding the filler slots in each clique, and summing the anchors. -/
private theorem complete (A : T → Assignment (Fin n))
    (P X : T → B → Assignment (Fin n)) {d e c : ℝ} {m : ℕ}
    (he : 0 ≤ e) (hm : Fintype.card (T × B) ≤ m)
    (hx : ∀ t b, sqNorm ((X t b).val - (A t).val * (P t b).val) ≤ e)
    (hp : ∀ t, sqNorm ((A t).val * (∑ b, (P t b).val) - (A t).val) ≤ c)
    (ha : sqNorm ((∑ t, (A t).val) - 1) ≤ d) :
    sqNorm ((∑ i : T × B, (X i.1 i.2).val) - 1) ≤
      3 * ((m : ℝ)^2 * e + (Fintype.card T : ℝ)^2 * c + d) := by
  let U (i : T × B) := (X i.1 i.2).val - (A i.1).val * (P i.1 i.2).val
  let V (t : T) := (A t).val * (∑ b, (P t b).val) - (A t).val
  have hU : sqNorm (∑ i, U i) ≤ (m : ℝ)^2 * e := by
    refine (sqNorm_sum_bound Finset.univ U (fun i _ => hx i.1 i.2)).trans
      (mul_le_mul_of_nonneg_right ?_ he)
    rw [Finset.card_univ]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) 2
  have hV : sqNorm (∑ t, V t) ≤ (Fintype.card T : ℝ)^2 * c := by
    simpa only [Finset.card_univ] using sqNorm_sum_bound Finset.univ V (fun t _ => hp t)
  have hsum : (∑ i : T × B, (X i.1 i.2).val) - 1 =
      (∑ i, U i) + (∑ t, V t) + ((∑ t, (A t).val) - 1) := by
    simp only [U, V, Fintype.sum_prod_type, Finset.sum_sub_distrib, Matrix.mul_sum]
    abel
  rw [hsum]
  exact (sqNorm_three_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hV) ha) (by norm_num))

/-- The price of repair depends only on the number of copies and slots,
and on the two local error coefficients. -/
private theorem assemble (k : ℕ) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : Type} [Fintype B] [Nonempty B] {n : ℕ},
      0 < n → Fintype.card B ≤ k →
      ∀ (A : Fin (k+1) → Assignment (Fin n)) (P : Fin (k+1) → B → Assignment (Fin n))
        (D : ℝ), 0 ≤ D →
      sqNorm ((∑ t, (A t).val) - 1) ≤ D →
      (∀ t u, t ≠ u → sqNorm ((A t).val * (A u).val) ≤ D) →
      (∀ t b c, b ≠ c → sqNorm ((P t b).val * (P t c).val) ≤ D) →
      (∀ t b, sqNorm ((1 - (A t).val) * (P t b).val * (A t).val) ≤ L * D) →
      (∀ t, sqNorm ((A t).val * (∑ b, (P t b).val) - (A t).val) ≤ C * D) →
      ∃ R : Fin (k+1) → B → Assignment (Fin n),
        (∑ t, ∑ b, (R t b).val) = 1 ∧
        (∀ t b u c, (t,b) ≠ (u,c) → (R t b).val * (R u c).val = 0) ∧
        (∀ t b, sqNorm ((R t b).val - (P t b).val * (A t).val) ≤ K * D) := by
  let m := (k+1) * k
  let E := 4 * L
  let U := 3 * ((m : ℝ)^2 * E + ((k+1 : ℕ) : ℝ)^2 * C + 1)
  let V := 3 * (E + E + 1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  obtain ⟨K, hK, hr⟩ := repair m
  refine ⟨2 * K * (U + V) + 2 * E, by positivity, ?_⟩
  intro B _ _ n hn hcard A P D hD hA hAA hPP hleak hcomplete
  have hm : Fintype.card (Fin (k+1) × B) ≤ m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hcard
  choose X hxA hAx hL' hR' using fun t b => compress hn (A t) (P t b)
  have hxL (t b) : sqNorm ((X t b).val - (A t).val * (P t b).val) ≤ E * D := by
    unfold E
    rw [mul_assoc]
    exact (hL' t b).trans (mul_le_mul_of_nonneg_left (hleak t b) (by norm_num))
  have hxR (t b) : sqNorm ((X t b).val - (P t b).val * (A t).val) ≤ E * D := by
    unfold E
    rw [mul_assoc]
    exact (hR' t b).trans (mul_le_mul_of_nonneg_left (hleak t b) (by norm_num))
  let Y (i : Fin (k+1) × B) := X i.1 i.2
  have hsum : sqNorm ((∑ i, (Y i).val) - 1) ≤ (U + V) * D := by
    refine (complete A P X (mul_nonneg hE hD) hm hxL hcomplete hA).trans ?_
    rw [Fintype.card_fin, add_mul]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg hV hD)
    unfold U
    exact le_of_eq (by ring)
  have hpairs (i j) (hij : i ≠ j) : sqNorm ((Y i).val * (Y j).val) ≤ (U + V) * D := by
    rw [add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg hU hD) ?_
    rcases i with ⟨t,b⟩
    rcases j with ⟨u,c⟩
    change sqNorm ((X t b).val * (X u c).val) ≤ V * D
    by_cases htu : t = u
    · subst u
      have hbc : b ≠ c := fun h => hij (Prod.ext rfl h)
      refine (within (A t) (P t b) (P t c) (X t b) (X t c) (hxL t b) (hxR t c)
        (hPP t b c hbc)).trans ?_
      unfold V
      exact le_of_eq (by ring)
    · refine (across (A t) (A u) (X t b) (X u c) (hAx t b) (hxA u c)).trans
        ((hAA t u htu).trans ?_)
      exact le_mul_of_one_le_left hD (by unfold V; linarith only [hE])
  obtain ⟨R, hsumR, hoR, hclose⟩ := hr hm hn Y ((U + V) * D) (by positivity) hsum hpairs
  rw [Fintype.sum_prod_type] at hsumR
  refine ⟨fun t b => R (t,b), hsumR, fun t b u c h => hoR (t,b) (u,c) h, ?_⟩
  intro t b
  have he : (R (t,b)).val - (P t b).val * (A t).val =
      ((R (t,b)).val - (Y (t,b)).val) + ((X t b).val - (P t b).val * (A t).val) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [he]
  refine (sqNorm_add_le _ _).trans ?_
  linarith only [hclose (t,b), hxR t b]

end Partition

/-- For a question with at most `k` answer colors, the repaired projections
partition the original space. A single squared-error coefficient works for
all dimensions, all question systems and all local projection assignments. -/
theorem partition (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {B : Type} [Fintype B] [Nonempty B] {n : ℕ}, 0 < n →
      ∀ (color : B → Fin k) (A : Fin (k+1) → Assignment (Fin n))
        (P : Fin (k+1) → Fin (k+1) → Assignment (Fin n)) (D : ℝ),
      Local color A P D →
      ∃ R : Fin (k+1) → B → Assignment (Fin n),
        (∑ t, ∑ b, (R t b).val) = 1 ∧
        (∀ t b u c, (t,b) ≠ (u,c) → (R t b).val * (R u c).val = 0) ∧
        (∀ t b, sqNorm ((R t b).val - (P t (color b).castSucc).val * (A t).val) ≤ K * D) := by
  obtain ⟨K, hK, hr⟩ := Partition.assemble k (L := 10 * ((k + 1 : ℕ) : ℝ)^2 + 16)
    (C := 2 + 2 * ((k + 1 : ℕ) : ℝ)^2) (by positivity) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro B _ _ n hn color A P D h
  have hc : Fintype.card B ≤ k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective color h.injective
  refine hr hn hc A (fun t b => P t (color b).castSucc) D h.nonneg h.anchor_sum
    h.anchor_pair ?_ h.leakage h.completeness
  intro t b c hbc
  exact h.copy_pair t _ _ (fun he => hbc (h.injective (Fin.castSucc_injective _ he)))

end Networks.Packing
