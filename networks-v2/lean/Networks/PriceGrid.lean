import Networks.PriceLowerApprox
import Networks.PriceAt
import Networks.RangeGridEnum

/-! The packed program body yields a single graph that works at every
positive signal scale. The nine contacts can depend on the base but the
price and the edge constants cannot. -/

noncomputable section

namespace Networks.Price

open Lupin Expansion Expansion.Projection Range

private def nine {α : Type} (x : Fin 8 → α) (y : α) : Fin 9 → α :=
  Fin.snoc (α := fun _ => α) x y

private theorem nine_castSucc {α : Type} (x : Fin 8 → α) (y : α) (i : Fin 8) :
    nine x y i.castSucc = x i := Fin.snoc_castSucc (α := fun _ => α) y x i

private theorem nine_last {α : Type} (x : Fin 8 → α) (y : α) :
    nine x y (Fin.last 8) = y := Fin.snoc_last (α := fun _ => α) y x

private theorem nine_value (p : Fin 8 → ℝ) {s : ℝ} (hs : 0 < s) (b : GridAmbient) :
    (∑ j, nine p s j * gridToNine b j) =
      s * gridFunctional (fun i => p i / s) b := by
  rw [Fin.sum_univ_castSucc (n := 8),gridFunctional,mul_add,Finset.mul_sum]
  simp only [nine_castSucc,nine_last,gridToNine_castSucc,gridToNine_last]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

private theorem nine_support (p : Fin 8 → ℝ) {s : ℝ} (hs : 0 < s) (z : GridAmbient)
    (h : ∀ b ∈ programBody,
      gridFunctional (fun i => p i / s) b ≤ gridFunctional (fun i => p i / s) z) :
    ∀ b ∈ programBody9, (∑ j, nine p s j * b j) ≤ ∑ j, nine p s j * gridToNine z j := by
  rintro _ ⟨b,hb,rfl⟩
  rw [nine_value p hs,nine_value p hs]
  exact mul_le_mul_of_nonneg_left (h b hb) hs.le

variable {J : Type} [Fintype J] [DecidableEq J] {L k Δ : ℕ}

theorem priced_at {E : Finset (Edge (Vertex J L (Fin 9)))} {A : ℝ}
    (hA : 0 ≤ A) (hbody : ∀ x ∈ programBody9, Supported E A programBody9 x)
    (coding : ProjectedCoding) (e : (Vertex J L (Fin 9) × Bool) ≃ Fin k)
    (hL : 2 ≤ L) (hE : ∀ j, cliqueEdges id (Fin L × Fin 9) j ⊆ E)
    (hd : Heat.Bounded Δ E) {l : CoreScore.Links} {T r ρ κ K : ℝ}
    (hl : DraftLinkWindow l) (hr : Exact.PosDyadic l.noise) (ht : Exact.PosDyadic l.weak)
    (he : Exact.PosDyadic l.edge) (hK : 0 ≤ K) (hwin : Heat.Window Δ l T κ K)
    (hr' : r = physicalR l) (hT : 0 < T) (hT1 : T ≤ 1 / 100)
    (hρ : ρ ≤ physicalT l ^ 2 * T) :
    PricedAt (reference e E) L (Fintype.card (J × Fin L)) r T ρ (K + k) (κ / 3) := by
  intro o ho hη hsmall
  have hL' : 0 < L := by omega
  have hA' : 0 < A + 1 := by positivity
  refine ⟨o.price r (1 / L) / (A + 1),div_pos hη hA',?_⟩
  intro q x y hx hy p s hs hp hpay hsup
  let z := gridSegmentPoint q (programTop q)
  have hz : gridToNine z ∈ programBody9 := ⟨z,(supported_top q).1,rfl⟩
  have hopen (j : Fin 9) :
      0 < gridToNine z j / (3 * L) ∧ gridToNine z j / (3 * L) < 1 := by
    cases j using Fin.lastCases with
    | last => rw [gridToNine_last]; exact topRank_bounds hL' q
    | cast i => rw [gridToNine_castSucc]; exact horizontalRank_bounds hL' q i
  have hc (j : Fin 9) : (nine x y j).Active r T ρ (gridToNine z j / (3 * L)) := by
    cases j using Fin.lastCases with
    | last => rw [nine_last,gridToNine_last]; exact hy
    | cast i => rw [nine_castSucc,gridToNine_castSucc]; exact hx i
  have heq (j : Fin 9) : nine p s j = (nine x y j).price r (gridToNine z j / (3 * L)) := by
    cases j using Fin.lastCases <;>
      simp only [nine_last,nine_castSucc,gridToNine_last,gridToNine_castSucc] <;> rfl
  have hpos (j : Fin 9) : 0 < nine p s j := by
    cases j using Fin.lastCases with
    | last => rw [nine_last]; exact hs
    | cast i => rw [nine_castSucc]; exact hp i
  have hpay' : (∑ j, nine p s j) * A ≤ o.price r (1 / L) := by
    rw [Fin.sum_univ_castSucc (n := 8)]
    simp only [nine_last,nine_castSucc]
    have hsum : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => (hp i).le
    linarith only [(lt_div_iff₀ hA').mp hpay,hsum,hs]
  have h := (hbody _ hz).core coding e hL hE hd hl hr ht he hK hwin hr' hT hT1 hρ
    o ho hη (by linarith only [hsmall]) (nine x y) hopen hc (nine p s) heq hpos hpay'
      (nine_support p hs z hsup)
  rw [Fin.sum_univ_castSucc (n := 8)] at h
  simp only [nine_last,nine_castSucc,gridToNine_last,gridToNine_castSucc] at h
  exact h

/-- All active dyadics lie on the same oriented support. The number of
ordinary vertices is the number of cliques times the number of anchors. -/
theorem priced_grid_of_coding (heat : Heat.Comparison) (coding : ProjectedCoding)
    (body : PackedBody programBody9) :
    ∃ k : ℕ, 0 < k ∧ ∃ H₀ : ScalarIC (Fin k), PricedGrid H₀ := by
  classical
  obtain ⟨J,fJ,L,hL,E,hloop,hclique,A,hA,hbody⟩ := body
  let V := Vertex J L (Fin 9)
  let k := Fintype.card (V × Bool)
  let e : (V × Bool) ≃ Fin k := Fintype.equivFin _
  let Δ := Fintype.card V + 1
  have hcard : k = 2 * (Fintype.card (J × Fin L) + 9 * L) := by
    simp [k,V,Vertex,Nat.mul_comm]
  have hk : 0 < k := by omega
  have hd : Heat.Bounded Δ E :=
    ⟨hloop,fun _ => Nat.le_succ_of_le (Finset.card_le_univ _),
      fun _ => Nat.le_succ_of_le (Finset.card_le_univ _)⟩
  refine ⟨k,hk,reference e E,L,Fintype.card (J × Fin L),hL,hcard,?_⟩
  intro δ hδ
  obtain ⟨T,_,hT,hT'⟩ := Exact.exists_posDyadic_between (le_refl (0 : ℝ))
    (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 100))
  have hT1 := hT'.le.trans (min_le_right _ _)
  obtain ⟨l,κ,K,hl,_,_,hr,ht,he,hκ,hK,hwin⟩ :=
    exists_window_lt heat Δ (Nat.succ_pos _) hT hT1 zero_lt_one
  let r := l.noise ^ 2
  have hr' : (r : ℝ) = physicalR l := by simp [r,physicalR]
  obtain ⟨ρ,hρ,hρ'⟩ := exists_rat_btwn (mul_pos (pow_pos hl.t_pos 2) hT)
  refine ⟨T,r,ρ,K + k,κ / 3,hT,hT'.trans_le (min_le_left _ _),
    hr'.symm ▸ physicalR_pos l,hρ,by positivity,by positivity,?_⟩
  exact priced_at hA hbody coding e hL hclique hd hl hr ht he hK hwin hr' hT hT1 hρ'.le

theorem priced_grid (heat : Heat.Comparison) (body : PackedBody programBody9) :
    ∃ k : ℕ, 0 < k ∧ ∃ H₀ : ScalarIC (Fin k), PricedGrid H₀ :=
  priced_grid_of_coding heat projectedCoding body

end Networks.Price

