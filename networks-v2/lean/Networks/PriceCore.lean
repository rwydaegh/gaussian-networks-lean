import Networks.PriceLower
import Networks.PriceLowerBase
import Networks.PriceWindow
import Networks.RangeExact

/-! Restore the powers in the finite-input comparison, pass to arbitrary
expected-power labels and transport the channel to one fixed user order.
The matrix assignments in the converse and the code construction may have
different dimensions. -/

noncomputable section

namespace Networks.Price

open Lupin Expansion.Projection

variable {V : Type} [Fintype V] {k : ℕ}

theorem sum_target (l : CoreScore.Links) (p : V → DraftPower) (x : V → ℝ) :
    (∑ i, target l p x i) = ∑ v, draftRankRate l (p v) (x v) / 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  simp only [target,rate,draftRankRate]
  ring

theorem reward_bound {E : Finset (V × V)} {l : CoreScore.Links} {p : V → DraftPower}
    {x : V → ℝ} {κ : ℝ} (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1)
    {n : ℕ} (P : V → Assignment (Fin n))
    (hprice : (∑ i, slope l (p i) (x i) * (rank (P i) - x i)) -
      κ * Expansion.loss E overlap P ≤ 0) :
    Heat.reward E l p x κ P / 2 ≤ ∑ i, target l p x i := by
  rw [Heat.reward,sum_target,← Finset.sum_div]
  simp_rw [fun i => draft_pair_eq l (p i) (hx i) (hx1 i) (rank (P i))]
  rw [Finset.sum_add_distrib]
  unfold slope at hprice
  linarith only [hprice]

variable [DecidableEq V]

/-- At fixed graph size the label price costs at most one extra unit
per sender. The Gap family uses its separate degree-local refinement. -/
theorem entropy_price {E : Finset (V × V)} {l : CoreScore.Links} {p : V → DraftPower}
    {x : V → ℝ} {κ K : ℝ} (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1)
    (htarget : ∀ i, 0 ≤ target l p x i) (hK : 0 ≤ K)
    (hcmp : Heat.FiniteComparison E l p x κ K)
    (hprice : ∀ {n : ℕ}, 0 < n → ∀ P : V → Assignment (Fin n),
      (∑ i, slope l (p i) (x i) * (rank (P i) - x i)) -
      κ * Expansion.loss E overlap P ≤ 0) :
    (draftChannel (Heat.incoming E) l p).EntropyPrice (∑ i, target l p x i) K := by
  apply ScalarIC.FiniteEntropyPrice.entropyPrice
  refine ⟨Finset.sum_nonneg fun i _ => htarget i,hK,?_⟩
  intro n hn ν _ hs hp ht
  obtain ⟨P,hP⟩ := hcmp hn ν hs hp ht
  exact hP.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (reward_bound hx hx1 P (hprice hn P)) (Nat.cast_nonneg _)) _)

private def ones : CoreScore.Links :=
  ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one⟩

private def unitPower : DraftPower := ⟨1,1,zero_lt_one,zero_lt_one⟩

/-- Only the oriented graph and the user order determine this reference
mask. No chosen scale or target occurs here. -/
def reference (e : (V × Bool) ≃ Fin k) (E : Finset (V × V)) : ScalarIC (Fin k) :=
  reindex e (draftChannel (Heat.incoming E) ones (fun _ => unitPower))

omit [Fintype V] in
theorem gain_mask (a : V → Finset V) (l : CoreScore.Links) (p : V → DraftPower)
    (i j : V × Bool) :
    draftGain a ones (fun _ => unitPower) i j = 0 ↔ draftGain a l p i j = 0 := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp [draftGain,ones,unitPower,(p j).first_pos.ne',(p j).second_pos.ne',
      l.weak_pos.ne',l.noise_pos.ne']
  split_ifs <;> simp [l.weak_pos.ne',l.edge_pos.ne',(p j).first_pos.ne']

theorem core_at {E : Finset (V × V)} (e : (V × Bool) ≃ Fin k)
    {l : CoreScore.Links} {p : V → DraftPower} {x : V → ℝ} {T κ K C : ℝ}
    (hl : DraftLinkWindow l) (hr : Exact.PosDyadic l.noise) (ht : Exact.PosDyadic l.weak)
    (he : Exact.PosDyadic l.edge) (ha : ∀ i, Exact.PosDyadic (p i).first)
    (hb : ∀ i, Exact.PosDyadic (p i).second) (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1)
    (hw : ∀ i, DraftPriceWindow l (p i) (x i) T) (hK : 0 ≤ K)
    (hcmp : Heat.FiniteComparison E l p x κ K)
    (hprice : ∀ {n : ℕ}, 0 < n → ∀ P : V → Assignment (Fin n),
      (∑ i, slope l (p i) (x i) * (rank (P i) - x i)) -
      κ * Expansion.loss E overlap P ≤ 0)
    (hregion : (target l p x ∘ e.symm) ∈ (reindex e (draftChannel (Heat.incoming E) l p)).region)
    (hC : (∑ v, draftRankRate l (p v) (x v) / 2) = C) :
    Range.CoreAt (reference e E) T (K + k) C := by
  have hbnd (i : V × Bool) : 0 < target l p x i ∧ target l p x i < 3 * T / 4 :=
    rate_bounds l hl (p i.1) (hx _) (hx1 _) (hw _) i.2
  have hs : (∑ i, (target l p x ∘ e.symm) i) = ∑ i, target l p x i :=
    e.symm.sum_comp (target l p x)
  refine ⟨reindex e (draftChannel (Heat.incoming E) l p),target l p x ∘ e.symm,
    fun i j => gain_mask (Heat.incoming E) l p (e.symm i) (e.symm j),?_,fun _ => rfl,
    hregion,fun i => hbnd (e.symm i),hs.trans ((sum_target l p x).trans hC),?_⟩
  · intro i j h
    exact (draftGain_dyadic (Heat.incoming E) l p hr ht he ha hb
      (e.symm i) (e.symm j)).resolve_left h
  · rw [hs]
    have h := (entropyPrice_reindex e (entropy_price hx hx1 (fun i => (hbnd i).1.le)
      hK hcmp hprice)).dependencePrice
    rwa [Fintype.card_fin] at h

/-- The finite-dimensional coding statement is independent of the
choice of supporting functional and the price comparison. -/
def ProjectedCoding : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {E : Finset (V × V)} {x : V → ℝ}
    (e : (V × Bool) ≃ Fin k) (l : CoreScore.Links) (p : V → DraftPower),
    (∀ i, 0 < x i) → (∀ i, x i < 1) → ApproxApproaches E x →
    (target l p x ∘ e.symm) ∈ (reindex e (draftChannel (Heat.incoming E) l p)).region

end Networks.Price
