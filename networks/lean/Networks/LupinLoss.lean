import Networks.CoreScore

/-!
The scalar loss accounting of Lupin (17)–(20). The inequalities from
entropy, clipping and the Gaussian endpoint comparison enter separately.
-/

noncomputable section

open scoped BigOperators

namespace Networks.LupinLoss

/-- The nonnegative divergence and excess trace terms in Lupin's loss B. -/
def totalDeficit {V : Type*} [Fintype V] (t : ℝ) (d e w : V → ℝ) : ℝ :=
  (∑ i, (d i + t * e i)) + ∑ i, w i

theorem totalDeficit_nonneg {V : Type*} [Fintype V] {t : ℝ} (ht : 0 ≤ t)
    {d e w : V → ℝ} (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ totalDeficit t d e w :=
  add_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (hd i) (mul_nonneg ht (he i)))
    (Finset.sum_nonneg fun i _ => hw i)

/-- The dormant trace in one direction, with the active threshold at one half. -/
def dormant (x : ℝ) : ℝ := if x < 1 / 2 then x else 0

/-- Pair the ordered eigenvalue lists before and after the contraction.
The lost dormant trace is bounded by the excess trace, including when an
eigenvalue crosses the active threshold. -/
theorem dormant_sum_le_of_trace_loss {ι : Type*} [Fintype ι]
    {x y : ι → ℝ} {w : ℝ} (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, y i ≤ x i)
    (hw : (∑ i, (x i - y i)) ≤ w) :
    (∑ i, dormant (x i)) ≤ (∑ i, dormant (y i)) + w := by
  calc
    (∑ i, dormant (x i)) ≤ ∑ i, (dormant (y i) + (x i - y i)) := by
      apply Finset.sum_le_sum
      intro i _
      unfold dormant
      by_cases hx : x i < 1 / 2
      · rw [ite_eq_left hx, ite_eq_left ((hxy i).trans_lt hx)]
        linarith
      · rw [ite_eq_right hx]
        exact add_nonneg (by split <;> simp [hy i]) (sub_nonneg.mpr (hxy i))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add_right hw _

/-- The coefficient simultaneously available on divergence, excess trace
and clipped leakage. -/
def commonLoss (c c₀ c₁ : ℝ) : ℝ := min c (min c₀ c₁)

/-- The common upper bound on t, ξ and σ² for the scalar accounting. -/
def noiseCutoff (c c₀ c₁ C : ℝ) : ℝ :=
  min 1 (commonLoss c c₀ c₁ / (12 * (C + 1)))

/-- The heat error allowance accounts for the original leakage being
larger than the clipped leakage. -/
def heatCutoff (c c₀ c₁ C M : ℝ) : ℝ :=
  commonLoss c c₀ c₁ / (4 * (C + 1) * (1 + M))

theorem commonLoss_pos {c c₀ c₁ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    0 < commonLoss c c₀ c₁ :=
  lt_min hc (lt_min hc₀ hc₁)

theorem noiseCutoff_pos {c c₀ c₁ C : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC : 0 ≤ C) : 0 < noiseCutoff c c₀ c₁ C := by
  exact lt_min (by norm_num) (div_pos (commonLoss_pos hc hc₀ hc₁) (by positivity))

theorem heatCutoff_pos {c c₀ c₁ C M : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hC : 0 ≤ C) (hM : 0 ≤ M) : 0 < heatCutoff c c₀ c₁ C M := by
  exact div_pos (commonLoss_pos hc hc₀ hc₁) (by positivity)

/-- Equation (20) with c₂ = min(c,c₀,c₁)/2. The hypotheses h17, h18 and h19
are equations (17), (18) and (19). D is the divergence part of B, w is
the excess trace, and L and L' are the original and clipped leakages.
The constants are independent of the dimension. -/
theorem absorb_priced_score
    {score gaussian clipped endpoints D w L L' t ξ σsq b c c₀ c₁ C M K D₀ : ℝ}
    (hD : 0 ≤ D) (hw : 0 ≤ w) (hL' : 0 ≤ L')
    (ht : 0 ≤ t) (hξ : 0 ≤ ξ) (hσ : 0 ≤ σsq) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (htmax : t ≤ noiseCutoff c c₀ c₁ C)
    (hξmax : ξ ≤ noiseCutoff c c₀ c₁ C)
    (hσmax : σsq ≤ noiseCutoff c c₀ c₁ C)
    (hbmax : b ≤ heatCutoff c c₀ c₁ C M)
    (hL : L ≤ M * (L' + w))
    (h17 : score ≤ gaussian - c * D + C * (t + ξ + σsq) * (D + w) +
      C * b * (D + w + t * L) + K * D₀)
    (h18 : gaussian ≤ clipped - c₀ * w)
    (h19 : clipped ≤ endpoints - c₁ * t * L') :
    score ≤ endpoints - commonLoss c c₀ c₁ / 2 * (D + w + t * L') + K * D₀ := by
  let m := commonLoss c c₀ c₁
  let B := D + w
  let Lclip := B + t * L'
  have hmD : m ≤ c := min_le_left _ _
  have hmw : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hmL : m ≤ c₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hB : 0 ≤ B := add_nonneg hD hw
  have htL' : 0 ≤ t * L' := mul_nonneg ht hL'
  have hLclip : 0 ≤ Lclip := add_nonneg hB htL'
  have ht1 : t ≤ 1 := htmax.trans (min_le_left _ _)
  have hnoise : t + ξ + σsq ≤ 3 * (m / (12 * (C + 1))) := by
    have H₁ : t ≤ m / (12 * (C + 1)) := htmax.trans (min_le_right _ _)
    have H₂ : ξ ≤ m / (12 * (C + 1)) := hξmax.trans (min_le_right _ _)
    have H₃ : σsq ≤ m / (12 * (C + 1)) := hσmax.trans (min_le_right _ _)
    linarith only [H₁, H₂, H₃]
  have hnoise' : C * (t + ξ + σsq) ≤ m / 4 := by
    calc
      C * (t + ξ + σsq) ≤ (C + 1) * (t + ξ + σsq) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (C + 1) * (3 * (m / (12 * (C + 1)))) :=
        mul_le_mul_of_nonneg_left hnoise (by positivity)
      _ = m / 4 := by
        field_simp [show C + 1 ≠ 0 by positivity]
        ring
  have hm_nonneg : 0 ≤ m / 4 :=
    (mul_nonneg hC (by positivity : 0 ≤ t + ξ + σsq)).trans hnoise'
  have hlow : t * w ≤ w := by simpa using mul_le_mul_of_nonneg_right ht1 hw
  have hF : D + w + t * L ≤ (1 + M) * Lclip := by
    have hfirst := mul_le_mul_of_nonneg_left hL ht
    have hsecond := mul_le_mul_of_nonneg_left hlow hM
    have hthird := mul_nonneg hM hD
    dsimp [Lclip, B]
    linarith only [hfirst, hsecond, hthird, htL']
  have hheat : C * b * (1 + M) ≤ m / 4 := by
    calc
      C * b * (1 + M) ≤ (C + 1) * b * (1 + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb) (by positivity)
      _ ≤ (C + 1) * heatCutoff c c₀ c₁ C M * (1 + M) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbmax (by positivity)) (by positivity)
      _ = m / 4 := by
        dsimp [heatCutoff, m]
        field_simp [show C + 1 ≠ 0 by positivity, show 1 + M ≠ 0 by positivity]
  have hnoise_final : C * (t + ξ + σsq) * B ≤ m / 4 * Lclip :=
    (mul_le_mul_of_nonneg_right hnoise' hB).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htL') hm_nonneg)
  have hheat_final : C * b * (D + w + t * L) ≤ m / 4 * Lclip := calc
    _ ≤ C * b * ((1 + M) * Lclip) := mul_le_mul_of_nonneg_left hF (mul_nonneg hC hb)
    _ = (C * b * (1 + M)) * Lclip := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hheat hLclip
  have hcost : m * Lclip ≤ c * D + c₀ * w + c₁ * t * L' := by
    have hD' := mul_le_mul_of_nonneg_right hmD hD
    have hw' := mul_le_mul_of_nonneg_right hmw hw
    have hL'' := mul_le_mul_of_nonneg_right hmL htL'
    dsimp [Lclip, B]
    linarith only [hD', hw', hL'']
  change score ≤ endpoints - m / 2 * Lclip + K * D₀
  change score ≤ gaussian - c * D + C * (t + ξ + σsq) * B +
    C * b * (D + w + t * L) + K * D₀ at h17
  linarith only [h17, h18, h19, hnoise_final, hheat_final, hcost]

/-- The clipped edge covariances pay for graph overlap, leaving half of
the bound's losses available. -/
theorem reserve_projection_edges {score endpoints B dormantPart covarianceEdges projectionEdges
    c₂ t ξ K D₀ : ℝ} (hB : 0 ≤ B) (hdormant : 0 ≤ dormantPart)
    (hc₂ : 0 ≤ c₂) (ht : 0 ≤ t) (hξ : 0 ≤ ξ)
    (hedges : projectionEdges ≤ 4 * covarianceEdges)
    (h20 : score ≤ endpoints - c₂ * (B + t * (dormantPart + ξ * covarianceEdges)) + K * D₀) :
    score ≤ endpoints - (c₂ * t * ξ / 8) * projectionEdges -
      c₂ / 2 * (B + t * (dormantPart + ξ * covarianceEdges)) + K * D₀ := by
  have hgraph := mul_le_mul_of_nonneg_left hedges (show 0 ≤ c₂ * t * ξ / 8 by positivity)
  have hcost := mul_nonneg hc₂ (add_nonneg hB (mul_nonneg ht hdormant))
  linarith only [h20, hgraph, hcost]

/-- The edge reserve after discarding the divergence and dormant losses. -/
theorem reserve_full_projection_edges {score endpoints B dormantPart covarianceEdges projectionEdges
    c₂ t ξ K D₀ : ℝ} (hB : 0 ≤ B) (hdormant : 0 ≤ dormantPart)
    (hc₂ : 0 ≤ c₂) (ht : 0 ≤ t) (hξ : 0 ≤ ξ)
    (hedges : projectionEdges ≤ 4 * covarianceEdges)
    (h20 : score ≤ endpoints - c₂ * (B + t * (dormantPart + ξ * covarianceEdges)) + K * D₀) :
    score ≤ endpoints - (c₂ * t * ξ / 4) * projectionEdges + K * D₀ := by
  have hgraph := mul_le_mul_of_nonneg_left hedges (show 0 ≤ c₂ * t * ξ / 4 by positivity)
  have hcost := mul_nonneg hc₂ (add_nonneg hB (mul_nonneg ht hdormant))
  linarith only [h20, hgraph, hcost]

open Expansion.Projection CoreScore

/-- The first Gaussian capacity endpoint uses this physical covariance. -/
def firstCov (r p x : ℝ) : ℝ := r * p / x

/-- The coefficient of the physical first input energy. -/
def firstPrice (r p x : ℝ) : ℝ := 1 / (r + firstCov r p x)

/-- The coefficient of the physical second input energy. -/
def secondPrice (p x : ℝ) : ℝ := 1 / (1 + (1 - p) / (1 - x))

theorem firstCov_div {r p x : ℝ} (hr : r ≠ 0) : firstCov r p x / r = p / x := by
  unfold firstCov
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hr]

theorem first_budget_price {r p x : ℝ} (hr : r ≠ 0) :
    firstPrice r p x * (r * p) = p / (1 + p / x) := by
  unfold firstPrice firstCov
  rw [mul_div_assoc, ← mul_one_add, one_div, mul_inv, mul_comm r⁻¹, mul_assoc,
    ← mul_assoc r⁻¹, inv_mul_cancel₀ hr, one_mul]
  simp only [div_eq_mul_inv, mul_comm p]

theorem second_budget_price (p x : ℝ) :
    secondPrice p x * (1 - p) = (1 - p) / (1 + (1 - p) / (1 - x)) := by
  simp [secondPrice, div_eq_mul_inv, mul_comm]

/-- Endpoints and restored energy costs in ordinary trace units. -/
def traceEndpoint (r p x n k : ℝ) : ℝ :=
  k * phi (firstCov r p x / r) + (n - k) * phi ((1 - p) / (1 - x)) +
  n * (firstPrice r p x * (r * p) + secondPrice p x * (1 - p))

theorem traceEndpoint_eq_mul_pair {r n : ℝ} (hr : r ≠ 0) (hn : n ≠ 0)
    (p : Split) (x k : ℝ) : traceEndpoint r p.a x n k = n * pair p x (k / n) := by
  simp only [traceEndpoint, firstCov_div hr, first_budget_price hr, second_budget_price, pair]
  field_simp [hn]
  ring

/-- The expected physical energy bounds replace the two prices in the
endpoint sum. This applies to averaged energies across posterior classes. -/
theorem restore_energy_prices {r p x n k A B : ℝ} (hr : 0 < r)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 < x) (hx1 : x < 1)
    (hA : A ≤ n * (r * p)) (hB : B ≤ n * (1 - p)) :
    k * phi (firstCov r p x / r) + (n - k) * phi ((1 - p) / (1 - x)) +
      firstPrice r p x * A + secondPrice p x * B ≤ traceEndpoint r p x n k := by
  have ha : 0 ≤ firstPrice r p x := by unfold firstPrice firstCov; positivity
  have hb : 0 ≤ secondPrice p x := by
    have := sub_nonneg.mpr hp1
    have := sub_pos.mpr hx1
    unfold secondPrice
    positivity
  have hAp := mul_le_mul_of_nonneg_left hA ha
  have hBp := mul_le_mul_of_nonneg_left hB hb
  unfold traceEndpoint
  linarith only [hAp, hBp]

/-- The rank in CoreScore is the ordinary trace divided by the word length. -/
theorem rank_eq_trace_div_n {n : ℕ} (X : Assignment (Fin n)) :
    rank X = X.val.trace / n := by
  simp [rank, Capacity.Edge.tau]

/-- The graph sum also divides each ordinary product trace by the word length. -/
theorem trace_edge_sum_eq_mul_loss {V : Type} {n : ℕ} (hn : 0 < n)
    (E : Finset (V × V)) (X : V → Assignment (Fin n)) :
    (∑ e ∈ E, ((X e.1).val * (X e.2).val).trace) =
      (n : ℝ) * Expansion.loss E overlap X := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Expansion.loss, overlap, Capacity.Edge.tau, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  field_simp [hn']

/-- The endpoint sum, restored physical energy allowance, and reserved loss
are exactly n times the doubled reward. -/
theorem trace_reward_eq_mul_reward {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
    (G : Layout I J T) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≠ 0)
    (u κ : ℝ) (a b : Split) (X : Vertex J T → Assignment (Fin n)) :
    (∑ c : J × T, traceEndpoint r a.a (1 / (Fintype.card T : ℝ)) n (X (.inl c)).val.trace) +
    (∑ t : T, traceEndpoint r b.a (u / (Fintype.card T : ℝ)) n (X (.inr t)).val.trace) -
    κ * (∑ e ∈ Expansion.edges G.p G.edges, ((X e.1).val * (X e.2).val).trace) =
      (n : ℝ) * reward G u κ a b X := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [traceEndpoint_eq_mul_pair hr hn', trace_edge_sum_eq_mul_loss hn, ← rank_eq_trace_div_n,
    reward, ← Finset.mul_sum, mul_sub, mul_add]
  ring

end Networks.LupinLoss
