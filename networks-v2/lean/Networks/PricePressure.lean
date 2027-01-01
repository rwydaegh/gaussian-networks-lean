import Networks.Expansion
import Mathlib.Tactic.FieldSimp

/-! The projection residual pays for an arbitrary vector of readout prices.
The readout coordinates may have different target ranks. -/

noncomputable section

namespace Networks.Price

open Expansion Expansion.Projection

variable {J R : Type} [Fintype J] [Fintype R] {L n : ℕ}

omit [Fintype R] in
/-- Only the ordinary cliques contribute partition errors to the residual.
The coefficient bounds the multiplicity with which an edge can be charged. -/
private theorem residual_le_of_incidence (hn : 0 < n)
    (E : Finset (Edge ((J × Fin L) ⊕ (Fin L × R))))
    (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n))
    {B : ℝ} (hB : ∀ e ∈ E, coefficient (cliqueEdges id (Fin L × R)) e ≤ B) :
    residual id E P ≤ (Fintype.card J : ℝ) - (∑ a, rank (P (.inl a))) +
      B * loss E overlap P := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hi : ∀ j : J, Function.Injective fun t : Fin L => id (j,t) :=
    fun _ _ _ h => congrArg Prod.snd h
  rw [residual_eq hi E hE P]
  unfold defect loss
  rw [Finset.mul_sum]
  exact add_le_add le_rfl (Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_right (hB e he) (overlap_nonneg _ _))

omit [Fintype R] in
/-- Only the ordinary cliques contribute partition errors to the residual.
The coefficient bounds the multiplicity with which an edge can be charged. -/
theorem residual_le (hn : 0 < n)
    (E : Finset (Edge ((J × Fin L) ⊕ (Fin L × R))))
    (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n)) :
    residual id E P ≤ (Fintype.card J : ℝ) - (∑ a, rank (P (.inl a))) +
      (1 + 2 * (Fintype.card J : ℝ)) * loss E overlap P :=
  residual_le_of_incidence hn E hE P fun e _ => coefficient_le _ e

private theorem coefficient_le_three_of_disjoint {V : Type}
    (Q : J → Finset (Edge V)) (e : Edge V)
    (h : ∀ i j, e ∈ Q i → e ∈ Q j → i = j) :
    coefficient Q e ≤ 3 := by
  classical
  have hc : (Finset.univ.filter fun j => e ∈ Q j).card ≤ 1 :=
    Finset.card_le_one.mpr fun i hi j hj =>
      h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hc' : ((Finset.univ.filter fun j => e ∈ Q j).card : ℝ) ≤ 1 := by exact_mod_cast hc
  unfold coefficient
  linarith only [hc']

omit [Fintype R] in
/-- Each ordered edge occurs in at most one ordinary clique. -/
theorem residual_le_three (hn : 0 < n)
    (E : Finset (Edge ((J × Fin L) ⊕ (Fin L × R))))
    (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n)) :
    residual id E P ≤ (Fintype.card J : ℝ) - (∑ a, rank (P (.inl a))) +
      3 * loss E overlap P := by
  classical
  refine residual_le_of_incidence hn E hE P ?_
  intro e _
  refine coefficient_le_three_of_disjoint _ e ?_
  intro i j him hjm
  simp only [cliqueEdges, clique, Finset.mem_image] at him hjm
  obtain ⟨p, _, hp⟩ := him
  obtain ⟨q, _, hq⟩ := hjm
  exact congrArg Prod.fst (Sum.inl.inj (congrArg Prod.fst (hp.trans hq.symm)))

/-- The sum of the desired ordinary ranks is the number of cliques. Each
readout has L copies and the sum of their desired ranks is x/3. -/
theorem split_pressure (hL : 0 < L)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n))
    (x s : R → ℝ) (η : ℝ) :
    (∑ v : (J × Fin L) ⊕ (Fin L × R),
      Sum.elim (fun _ => η) (fun w : Fin L × R => s w.2) v *
      (rank (P v) - Sum.elim (fun _ => 1 / (L : ℝ))
        (fun w : Fin L × R => x w.2 / (3 * L)) v)) =
    η * ((∑ a, rank (P (.inl a))) - Fintype.card J) +
    ∑ j, s j * ((∑ ℓ, rank (P (.inr (ℓ,j)))) - x j / 3) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- A weighted supporting inequality and a uniform bound on the residual
give the price inequality in doubled nats for every finite assignment. -/
theorem pressure (hL : 0 < L) (hn : 0 < n)
    (E : Finset (Edge ((J × Fin L) ⊕ (Fin L × R))))
    (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n))
    (x s : R → ℝ) {K η κ : ℝ}
    (hread : (∑ j, s j * ((∑ ℓ, rank (P (.inr (ℓ,j)))) - x j / 3)) ≤
      (∑ j, s j) * K * residual id E P)
    (hη : 0 ≤ η) (hpay : (∑ j, s j) * K ≤ η)
    (hprice : η * (1 + 2 * (Fintype.card J : ℝ)) ≤ κ) :
    (∑ v : (J × Fin L) ⊕ (Fin L × R),
      Sum.elim (fun _ => η) (fun w : Fin L × R => s w.2) v *
      (rank (P v) - Sum.elim (fun _ => 1 / (L : ℝ))
        (fun w : Fin L × R => x w.2 / (3 * L)) v)) -
      κ * loss E overlap P ≤ 0 := by
  rw [split_pressure hL P x s η]
  have hF : 0 ≤ loss E overlap P := Finset.sum_nonneg fun _ _ => overlap_nonneg _ _
  have habsorb := hread.trans
    ((mul_le_mul_of_nonneg_right hpay (residual_nonneg id E P)).trans
      (mul_le_mul_of_nonneg_left (residual_le hn E hE P) hη))
  linarith only [habsorb, mul_le_mul_of_nonneg_right hprice hF]

/-- The price window may be chosen independently of the number of
ordinary cliques, since they are disjoint. -/
theorem pressure_three (hL : 0 < L) (hn : 0 < n)
    (E : Finset (Edge ((J × Fin L) ⊕ (Fin L × R))))
    (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (P : (J × Fin L) ⊕ (Fin L × R) → Assignment (Fin n))
    (x s : R → ℝ) {K η κ : ℝ}
    (hread : (∑ j, s j * ((∑ ℓ, rank (P (.inr (ℓ,j)))) - x j / 3)) ≤
      (∑ j, s j) * K * residual id E P)
    (hη : 0 ≤ η) (hpay : (∑ j, s j) * K ≤ η)
    (hprice : 3 * η ≤ κ) :
    (∑ v : (J × Fin L) ⊕ (Fin L × R),
      Sum.elim (fun _ => η) (fun w : Fin L × R => s w.2) v *
      (rank (P v) - Sum.elim (fun _ => 1 / (L : ℝ))
        (fun w : Fin L × R => x w.2 / (3 * L)) v)) -
      κ * loss E overlap P ≤ 0 := by
  rw [split_pressure hL P x s η]
  have hF : 0 ≤ loss E overlap P := Finset.sum_nonneg fun _ _ => overlap_nonneg _ _
  have habsorb := hread.trans
    ((mul_le_mul_of_nonneg_right hpay (residual_nonneg id E P)).trans
      (mul_le_mul_of_nonneg_left (residual_le_three hn E hE P) hη))
  linarith only [habsorb, mul_le_mul_of_nonneg_right hprice hF]

end Networks.Price
