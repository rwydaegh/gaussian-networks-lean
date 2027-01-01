import Networks.PriceCore
import Networks.PriceGraph
import Networks.PriceContacts

/-! Operational rate and dependence price at an arbitrary supported
vector of ranks, with one contact shared by all ordinary vertices. -/

noncomputable section

namespace Networks.Price

open Lupin Expansion Expansion.Projection Range

variable {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
  {L k Δ : ℕ}

private theorem slot_open (hL : 2 ≤ L) : 0 < 1 / (L : ℝ) ∧ 1 / (L : ℝ) < 1 := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  exact ⟨div_pos zero_lt_one (zero_lt_one.trans h),(div_lt_one (zero_lt_one.trans h)).mpr h⟩

omit [DecidableEq J] [DecidableEq R] in
theorem contact_sum (J : Type) [Fintype J] (L : ℕ) (r : ℝ) (o : Contact)
    (x : R → ℝ) (c : R → Contact) :
    (∑ v : Vertex J L R, (Sum.elim (fun _ => o) (fun w : Fin L × R => c w.2) v).rate
      r (ranks J L x v)) =
      oldRate L (Fintype.card (J × Fin L)) r o +
        L * ∑ j, (c j).rate r (x j / (3 * L)) := by
  rw [Fintype.sum_sum_type]
  simp only [ranks,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,oldRate]
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The order of constants is essential. The link window and the penalty
are chosen before the supported point or its contacts. -/
theorem Supported.core {E : Finset (Edge (Vertex J L R))} {A : ℝ}
    {B : Set (R → ℝ)} {x : R → ℝ} (h : Supported E A B x)
    (coding : ProjectedCoding) (e : (Vertex J L R × Bool) ≃ Fin k)
    (hL : 2 ≤ L) (hE : ∀ j, cliqueEdges id (Fin L × R) j ⊆ E)
    (hd : Heat.Bounded Δ E) {l : CoreScore.Links} {T r ρ κ K : ℝ}
    (hl : DraftLinkWindow l) (hr : Exact.PosDyadic l.noise) (ht : Exact.PosDyadic l.weak)
    (he : Exact.PosDyadic l.edge) (hK : 0 ≤ K) (hwin : Heat.Window Δ l T κ K)
    (hr' : r = physicalR l) (hT : 0 < T) (hT1 : T ≤ 1 / 100)
    (hρ : ρ ≤ physicalT l ^ 2 * T)
    (o : Contact) (ho : o.Active r T ρ (1 / L))
    (hη : 0 < o.price r (1 / L)) (hκ : 3 * o.price r (1 / L) ≤ κ)
    (c : R → Contact) (hx : ∀ j, 0 < x j / (3 * L) ∧ x j / (3 * L) < 1)
    (hc : ∀ j, (c j).Active r T ρ (x j / (3 * L)))
    (s : R → ℝ) (hs : ∀ j, s j = (c j).price r (x j / (3 * L)))
    (hs' : ∀ j, 0 < s j) (hpay : (∑ j, s j) * A ≤ o.price r (1 / L))
    (hsup : ∀ b ∈ B, (∑ j, s j * b j) ≤ (∑ j, s j * x j)) :
    CoreAt (reference e E) T (K + k)
      (oldRate L (Fintype.card (J × Fin L)) r o + L * ∑ j, (c j).rate r (x j / (3 * L))) := by
  let a : Vertex J L R → Contact := Sum.elim (fun _ => o) (fun w => c w.2)
  have hopen (v : Vertex J L R) : 0 < ranks J L x v ∧ ranks J L x v < 1 := by
    cases v with
    | inl v => exact slot_open hL
    | inr w => exact hx w.2
  have ha (v : Vertex J L R) : (a v).Active r T ρ (ranks J L x v) := by
    cases v with
    | inl v => exact ho
    | inr w => exact hc w.2
  choose p hp hq hw hsl hrate using fun v => contact_power l hr' hT hT1 hρ (ha v)
  have hpos := fun i => (hopen i).1
  have hlt := fun i => (hopen i).2
  refine core_at e hl hr ht he hp hq hpos hlt hw hK (hwin E hd p _ hpos hlt hw)
    ?_ (coding e l p hpos hlt h.1) ?_
  · intro n hn P
    have hu (v : Vertex J L R) : slope l (p v) (ranks J L x v) =
        Sum.elim (fun _ => o.price r (1 / L)) (fun w : Fin L × R => s w.2) v := by
      rw [slope,hsl]
      cases v with
      | inl v => rfl
      | inr w => exact (hs w.2).symm
    simp_rw [hu]
    exact h.bound (by omega) hE hs' hsup hη.le hpay hκ hn P
  · simp_rw [hrate]
    exact contact_sum J L r o x c

end Networks.Price
