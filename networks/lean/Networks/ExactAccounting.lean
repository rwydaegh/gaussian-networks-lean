import Networks.Accounting

/-!
Entropy accounting for the exact-capacity relay construction. The profile
groups the common observation and the output of the J relay in its single
coordinate J. All rates and entropy differences are per channel use.
-/

noncomputable section

namespace Networks.Exact

open Accounting Finset

variable {m : ℕ}

/-- The two entrance observations in each cell. -/
def gatesAB : Set (Obs m m) := (⋃ t, row t) ∪ ⋃ i, col i

/-- Total correlation among all the A and B observations. -/
def totalAB (P : Profile (Obs m m)) : ℝ :=
  (∑ t, ∑ i, P.H (A t i)) + (∑ i, ∑ t, P.H (B t i)) - P.H gatesAB

/-- Adding the grouped (W,J) coordinate adds its information about A and B
to the total correlation of the cell observations. -/
theorem total_eq_totalAB_add_info (P : Profile (Obs m m)) :
    total P = totalAB P + P.info gatesAB J := by
  have hg : (gates : Set (Obs m m)) = gatesAB ∪ J := by
    unfold gatesAB gates side
    ac_rfl
  unfold total totalAB Profile.info
  rw [hg]
  linarith only

/-- The sum of the two cell link capacities over all cells. -/
def baseRate (m : ℕ) (a d : ℝ) : ℝ := (m : ℝ) * (m : ℝ) * (a + d)

def slack (m : ℕ) (a d f R : ℝ) : ℝ := baseRate m a d + f - R

/-- Hypotheses from the three cuts, the coherent-link prediction bound,
data processing at the cell relays, and the row Markov and core bounds.
T₁ is the entrance total correlation before the J observation is added. -/
structure AccountingInputs (P : Profile (Obs m m)) (a d C K w j f R T₁ : ℝ) : Prop where
  entrance : R ≤ baseRate m a d + w - T₁
  entranceIncrement : total P - T₁ ≤ j
  thirdCut : R ≤ P.H gatesAB + 2 * deficit P d + f
  destCut : R ≤ P.H (dest ∪ Z)
  boundA : ∀ t i, P.H (A t i) ≤ a
  boundB : ∀ t i, P.H (B t i) ≤ d
  boundL : ∀ t i, P.H (L t i) ≤ a
  boundD : ∀ t i, P.H (D t i) ≤ d
  boundZ : P.H Z ≤ f
  cell : ∀ t i, d - 5 * (d - P.H (D t i)) ≤
    P.info (A t i ∪ B t i) (V t i ∪ W t i)
  markov : ∀ t i, P.info (row t ∪ V t i) side = P.info (row t) side
  core : ∀ t, (∑ i, P.info (A t i) (V t i)) ≤ C + K * rowTC P t

variable {P : Profile (Obs m m)} {a d C K w j f R T₁ : ℝ}

private theorem grid_ceiling {x : Fin m → Fin m → ℝ} {c : ℝ} (hb : ∀ t i, x t i ≤ c) :
    (∑ t, ∑ i, x t i) ≤ (m : ℝ) * (m : ℝ) * c := by
  have hs := Finset.sum_le_sum (s := univ) (fun t _ =>
    Finset.sum_le_sum (s := univ) (fun i _ => hb t i))
  simpa [mul_assoc] using hs

private theorem grid_subadd (X : Fin m → Fin m → Set (Obs m m))
    (hd : ∀ t i s l, (t, i) ≠ (s, l) → Disjoint (X t i) (X s l)) :
    P.H (⋃ t, ⋃ i, X t i) ≤ ∑ t, ∑ i, P.H (X t i) := by
  refine (P.univ_le (fun t => ⋃ i, X t i) ?_).trans ?_
  · intro t s hts
    refine Set.disjoint_left.mpr ?_
    intro x hxt hxs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxt
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hxs
    exact Set.disjoint_left.mp (hd t i s l (fun h => hts (congrArg Prod.fst h))) hi hl
  · refine Finset.sum_le_sum fun t _ => P.univ_le (X t) ?_
    intro i l hil
    exact hd t i t l (fun h => hil (congrArg Prod.snd h))

/-- The core dependence price uses the A rows, whose total correlations
sum to at most the total correlation of the two entrance observations. -/
theorem rowTC_le_totalAB (P : Profile (Obs m m)) :
    (∑ t, rowTC P t) ≤ totalAB P := by
  have hdis : Disjoint (⋃ t, row t : Set (Obs m m)) (⋃ i, col i) := by
    simp [Set.disjoint_left, row, col, A, B]
    grind
  have hrow : P.H (⋃ t, row t) ≤ ∑ t, P.H (row t) := by
    apply P.univ_le
    intro t s hts
    simp [Set.disjoint_left, row, A]
    grind
  have hcol : P.H (⋃ i, col i) ≤ ∑ i, ∑ t, P.H (B t i) := by
    apply grid_subadd
    intro i t l s hn
    simp [B]
    grind
  unfold totalAB gatesAB
  simp only [rowTC, Finset.sum_sub_distrib]
  linarith only [P.subadd hdis, hrow, hcol]

/-- The destination loses at least the sum of the coherent-link deficits. -/
theorem exact_deficit_bounds (h : AccountingInputs P a d C K w j f R T₁) :
    0 ≤ deficit P d ∧ deficit P d ≤ slack m a d f R := by
  refine ⟨Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (h.boundD t i), ?_⟩
  have hdz : Disjoint (dest : Set (Obs m m)) Z := by simp [dest, Accounting.D, L, Z]
  have hld : Disjoint (⋃ t, ⋃ i, L t i : Set (Obs m m)) (⋃ t, ⋃ i, Accounting.D t i) := by
    simp [Set.disjoint_left, L, Accounting.D]
    grind
  have hcut := h.destCut.trans (P.subadd hdz)
  have hL : P.H (⋃ t, ⋃ i, L t i) ≤ (m : ℝ) * (m : ℝ) * a := by
    refine (grid_subadd L ?_).trans (grid_ceiling h.boundL)
    intro t i s l hn
    simp [L]
    grind
  have hD : P.H (⋃ t, ⋃ i, Accounting.D t i) ≤ ∑ t, ∑ i, P.H (Accounting.D t i) := by
    apply grid_subadd
    intro t i s l hn
    simp [Accounting.D]
    grind
  unfold dest at hcut
  simp only [slack, baseRate, deficit, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hcut, P.subadd hld, hL, hD, h.boundZ]

/-- The third cut pays for dependence among A and B without charging
the information in the common observation or the J output. -/
theorem totalAB_le_slack (h : AccountingInputs P a d C K w j f R T₁) :
    totalAB P ≤ 3 * slack m a d f R := by
  have ha := grid_ceiling h.boundA
  have hb := grid_ceiling (fun i t => h.boundB t i)
  have hδ := (exact_deficit_bounds h).2
  unfold slack baseRate at hδ
  unfold totalAB slack baseRate
  linarith only [h.thirdCut, ha, hb, hδ]

private theorem exact_cell (h : AccountingInputs P a d C K w j f R T₁) (t i : Fin m) :
    d - 5 * (d - P.H (Accounting.D t i)) ≤
      P.info (A t i) (V t i) + colTC P i + P.info (row t) side := by
  have hab : Disjoint (A t i) (B t i) := by simp [A, B]
  have hvw : Disjoint (V t i) (W t i) := by simp [V, W, B, J]
  refine ((h.cell t i).trans (P.regroup hab hvw)).trans ?_
  refine add_le_add (add_le_add le_rfl (side_le_column P t i)) ?_
  rw [← h.markov t i, insert_side]
  apply P.info_mono _ _ ?_
  · exact Set.union_subset_union (Set.subset_iUnion (A t) i) (Set.Subset.refl _)
  · exact Set.union_subset_union (Set.Subset.refl _) (Set.subset_iUnion col i)
  · simp [Set.disjoint_left, row, side, col, A, B, V, J]

private theorem exact_row (h : AccountingInputs P a d C K w j f R T₁) (t : Fin m) :
    (m : ℝ) * d - 5 * (∑ i, (d - P.H (Accounting.D t i))) ≤
      C + K * rowTC P t + (∑ i, colTC P i) + (m : ℝ) * P.info (row t) side := by
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => exact_cell h t i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (5 : ℝ), Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs.trans (add_le_add (add_le_add (h.core t) le_rfl) le_rfl)

/-- The cell and row estimates account for the two sources of dependence
separately. There is one copy of the core per user. -/
theorem exact_dependence_bound (h : AccountingInputs P a d C K w j f R T₁) (hK : 0 ≤ K) :
    (m : ℝ) * ((m : ℝ) * d - C) ≤
      5 * deficit P d + K * totalAB P + (m : ℝ) * total P := by
  have hs := Finset.sum_le_sum (s := univ) (fun t _ => exact_row h t)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (5 : ℝ), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ K,
    ← Finset.mul_sum _ (fun t => P.info (row t) side) (m : ℝ)] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hrow := mul_le_mul_of_nonneg_left (rowTC_le_totalAB P) hK
  have hcols := mul_le_mul_of_nonneg_left (columns_le_side P) hm
  have htot : sideTC P + (∑ t, P.info (row t) side) ≤ total P := by
    have hr := Finset.sum_nonneg (s := univ) fun t _ => rowTC_nonneg P t
    linarith only [rows_le_total P, hr]
  have htot' := mul_le_mul_of_nonneg_left htot hm
  unfold deficit
  linarith only [hs, hrow, hcols, htot']

/-- Converse accounting bound for the scalar power-split optimization. -/
theorem exact_accounting (h : AccountingInputs P a d C K w j f R T₁) (hK : 0 ≤ K) :
    0 ≤ slack m a d f R ∧
      (m : ℝ) * ((m : ℝ) * d - C - w + f - j) ≤
        ((m : ℝ) + 5 + 3 * K) * slack m a d f R := by
  obtain ⟨hδ₀, hδ⟩ := exact_deficit_bounds h
  refine ⟨hδ₀.trans hδ, ?_⟩
  have htot : total P ≤ slack m a d f R + w - f + j := by
    unfold slack
    linarith only [h.entrance, h.entranceIncrement]
  have htot' := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg m)
  have hAB := mul_le_mul_of_nonneg_left (totalAB_le_slack h) hK
  linarith only [exact_dependence_bound h hK, hδ, htot', hAB]

end Networks.Exact
