import Networks.PriceGapChannel

/-! Uniform power and gain estimates for the paired channel. -/

noncomputable section

namespace Networks.PriceGap

open GapCore Lupin

variable {S : Type} [Fintype S] {l : CoreScore.Links} {p : DraftPower} {T : ℝ}

/-- The two direct gain squares, divided by their slot ranks, are the
same active SNRs used for the contact prices. -/
theorem active_bound (hl : DraftLinkWindow l)
    (hp : DraftPriceWindow l p (slotRank S false) T) (b : Bool) :
    |(directGain (links l p) b : ℝ)^2 / slotRank S b - T| ≤ physicalT l := by
  have ht : physicalT l ^ 2 * T ≤ physicalT l := by
    have ht' : physicalT l ≤ 1 := hl.t_small.le.trans (by norm_num)
    have hT : T ≤ 1 := hp.snr_small.trans (by norm_num)
    calc
      _ ≤ physicalT l ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hT
      _ ≤ physicalT l := by simpa [sq] using mul_le_mul_of_nonneg_left ht' hl.t_pos.le
  cases b
  · exact hp.activeA.trans ht
  · simpa only [directGain, links, Rat.cast_mul, mul_pow, slotRank, draftSecondSNR,
      draftPowerB, physicalR] using hp.activeB.trans ht

theorem rate_bounds (hS : 1 < Fintype.card S) (hl : DraftLinkWindow l)
    (hp : DraftPriceWindow l p (slotRank S false) T) (b : Bool) :
    0 < pairedTarget (T := S) (links l p) b ∧
      pairedTarget (T := S) (links l p) b < Real.log 2 / 2 := by
  apply pairedTarget_bounds hS _ _ b
  · intro j
    cases j
    · exact p.first_pos.ne'
    · exact (mul_pos l.noise_pos p.second_pos).ne'
  · intro j
    have hu := (abs_le.mp (active_bound hl hp j)).2
    exact (div_le_one (rank_open hS j).1).mp
      (by linarith only [hu, hp.snr_small, hl.t_small])

/-- Even the two gain roots before normalization are at most one. -/
theorem links_unit (hS : 1 < Fintype.card S) (hl : DraftLinkWindow l)
    (hξ : physicalXi l ≤ 1) (hp : DraftPriceWindow l p (slotRank S false) T) :
    l.noise ≤ 1 ∧ l.weak ≤ 1 ∧ l.edge ≤ 1 ∧ p.first ≤ 1 ∧ p.second ≤ 1 := by
  have hγ : 0 < draftGamma l := lt_of_lt_of_le (by norm_num) hl.gamma_lo
  have hr : physicalR l ≤ 1 := by
    rw [hl.r_eq]
    exact sub_le_self _ (mul_pos hγ hl.t_pos).le
  have hr' : 1 / 2 < physicalR l := by
    linarith only [hl.r_eq, mul_le_mul_of_nonneg_right hl.gamma_hi hl.t_pos.le, hl.t_small]
  have hs {q : ℚ} (hq : 0 < q) (hq' : (q : ℝ)^2 ≤ 1) : q ≤ 1 := by
    have h : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    exact_mod_cast (sq_le_sq₀ h zero_le_one).mp (by simpa using hq' : (q : ℝ)^2 ≤ 1 ^ 2)
  obtain ⟨hx,hx'⟩ := rank_open hS false
  have ha := (draft_normalized_gains_lt_one l hl hξ p hx hx' hp).1
  refine ⟨hs l.noise_pos hr, hs l.weak_pos (hl.t_small.le.trans (by norm_num)),
    hs l.edge_pos hξ, ha.le, hs p.second_pos ?_⟩
  have hv : draftSecondSNR l p (slotRank S false) ≤ 1 / 50 := by
    have hu := (abs_le.mp (active_bound hl hp true)).2
    change ((l.noise * p.second : ℚ) : ℝ)^2 / (1 - slotRank S false) - T ≤ physicalT l at hu
    rw [Rat.cast_mul, mul_pow] at hu
    change draftSecondSNR l p (slotRank S false) - T ≤ physicalT l at hu
    linarith only [hu, hp.snr_small, hl.t_small]
  have hs' := (div_le_iff₀ (sub_pos.mpr hx')).mp hv
  change physicalR l * (p.second : ℝ)^2 ≤ 1 / 50 * (1 - slotRank S false) at hs'
  apply (mul_le_mul_iff_right₀ (physicalR_pos l)).mp
  rw [mul_one]
  linarith only [hs', hr', hx]

omit [Fintype S] in
/-- Actual normalized coefficients are bounded by one, for every
placement of the edges. This also covers the copied and padded graphs. -/
theorem Data.gain_abs_le_one {L D : ℕ} (a : Data L D)
    {J : Type} [DecidableEq J] [DecidableEq S] (E : EdgeSet J S)
    (i j : Users J S) : |(channel E a.links).gain i j| ≤ 1 := by
  obtain ⟨hr,ht,he,ha,hb⟩ := a.unit
  obtain ⟨hr',ht',he',ha',hb'⟩ := a.dyadic
  have hw : a.links.weak * a.links.edge ≤ 1 := by
    simpa using mul_le_mul ht he he'.1.le zero_le_one
  have hwa : a.links.weak * a.links.edge * a.links.a ≤ 1 := by
    simpa using mul_le_mul hw ha ha'.1.le zero_le_one
  have hwb : a.links.weak * a.links.b ≤ 1 := by
    simpa using mul_le_mul ht hb hb'.1.le zero_le_one
  have hra : a.links.noise * a.links.a ≤ 1 := by
    simpa using mul_le_mul hr ha ha'.1.le zero_le_one
  have hrb : a.links.noise * a.links.b ≤ 1 := by
    simpa using mul_le_mul hr hb hb'.1.le zero_le_one
  change |gain E a.links i j| ≤ 1
  rcases gain_dyadic E a.dyadic i j with hz | hp
  · simp [hz]
  rw [abs_of_pos hp.1]
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp only [gain] <;> split_ifs <;> first | assumption | exact zero_le_one

end Networks.PriceGap
