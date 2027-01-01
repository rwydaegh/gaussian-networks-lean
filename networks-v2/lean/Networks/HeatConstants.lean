import Networks.HeatInterface
import Networks.LupinDraft

/-! Uniform choices for the small-signal comparison. The gain tolerance
depends only on the degree and the constants in the local estimates.
It is fixed before contact levels, graphs and block lengths. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin

def sigma (ε : ℝ) (l : Links) (T : ℝ) : ℝ :=
  ε * Real.sqrt (physicalT l * T)

def contraction (Δ : ℕ) (ε : ℝ) (l : Links) (T : ℝ) : ℝ :=
  1 - ((Δ : ℝ) + 1) * sigma ε l T

structure Regime (Δ : ℕ) (ε : ℝ) (l : Links) (T : ℝ) : Prop where
  degree : 1 ≤ Δ
  eps_pos : 0 < ε
  eps_small : ε ≤ 1 / (1000 * ((Δ : ℝ) + 1))
  links : DraftLinkWindow l
  xi : physicalXi l ≤ ε ^ 2
  t : physicalT l ≤ ε ^ 4
  contact : 0 < T
  contact_le : T ≤ 1 / 100

variable {Δ : ℕ} {ε T : ℝ} {l : Links}

namespace Regime

theorem degree_eps (h : Regime Δ ε l T) : ((Δ : ℝ) + 1) * ε ≤ 1 / 1000 := by
  have he := (le_div_iff₀ (by positivity : 0 < 1000 * ((Δ : ℝ) + 1))).mp h.eps_small
  linarith only [he]

theorem eps_milli (h : Regime Δ ε l T) : ε ≤ 1 / 1000 := by
  linarith only [h.degree_eps, mul_nonneg (Nat.cast_nonneg Δ) h.eps_pos.le]

theorem eps_one (h : Regime Δ ε l T) : ε ≤ 1 := h.eps_milli.trans (by norm_num)

theorem eps_sq (h : Regime Δ ε l T) : ε ^ 2 ≤ ε := by
  nlinarith only [mul_le_of_le_one_left h.eps_pos.le h.eps_one]

theorem xi_eps (h : Regime Δ ε l T) : physicalXi l ≤ ε := h.xi.trans h.eps_sq

theorem t_small (h : Regime Δ ε l T) : physicalT l ≤ 1 / 1000000 := by
  exact h.t.trans ((pow_le_pow_left₀ h.eps_pos.le h.eps_milli 4).trans (by norm_num))

theorem t_eps (h : Regime Δ ε l T) : physicalT l ≤ ε := by
  exact h.t.trans (by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h.eps_sq 2).trans h.eps_sq)

theorem degree_xi (h : Regime Δ ε l T) : (Δ : ℝ) * physicalXi l ≤ 1 / 10 := by
  have hx := mul_le_mul_of_nonneg_left h.xi_eps (Nat.cast_nonneg Δ)
  linarith only [hx, h.degree_eps, h.eps_pos]

theorem sigma_pos (h : Regime Δ ε l T) : 0 < sigma ε l T :=
  mul_pos h.eps_pos (Real.sqrt_pos.mpr (mul_pos h.links.t_pos h.contact))

theorem sigma_eps (h : Regime Δ ε l T) : sigma ε l T ≤ ε := by
  refine mul_le_of_le_one_right h.eps_pos.le (Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩)
  have := mul_le_mul h.t_small h.contact_le h.contact.le (by norm_num)
  norm_num at this ⊢
  linarith only [this]

theorem sigma_sq (h : Regime Δ ε l T) :
    sigma ε l T ^ 2 = ε ^ 2 * (physicalT l * T) := by
  rw [sigma, mul_pow, Real.sq_sqrt (mul_pos h.links.t_pos h.contact).le]

theorem sigma_small (h : Regime Δ ε l T) : sigma ε l T ^ 2 ≤ 1 :=
  (pow_le_pow_left₀ h.sigma_pos.le h.sigma_eps 2).trans (h.eps_sq.trans h.eps_one)

theorem contraction_lo (h : Regime Δ ε l T) :
    99 / 100 ≤ contraction Δ ε l T := by
  have he := mul_le_mul_of_nonneg_left h.sigma_eps
    (by positivity : 0 ≤ (Δ : ℝ) + 1)
  unfold contraction
  linarith only [he, h.degree_eps]

theorem contraction_hi (h : Regime Δ ε l T) :
    contraction Δ ε l T ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) h.sigma_pos.le)

theorem r_lo (h : Regime Δ ε l T) : 99 / 100 ≤ physicalR l := by
  have hu := mul_le_mul h.links.gamma_hi h.t_small h.links.t_pos.le (by norm_num)
  rw [h.links.r_eq]
  linarith only [hu]

theorem r_hi (h : Regime Δ ε l T) : physicalR l ≤ 1 := by
  rw [h.links.r_eq]
  exact sub_le_self _ (mul_nonneg (le_trans (by norm_num) h.links.gamma_lo) h.links.t_pos.le)

theorem faint_eps (h : Regime Δ ε l T) : ε ≤ 1 / (6 * ((Δ : ℝ) + 1)) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.degree_eps]

end Regime

/-- The coefficient of the Fisher loss can be reduced if a proof
of the capped inequality uses a larger absolute constant. -/
def heatLoss (A : ℝ) : ℝ := min (1 / 256) ((33 / 100) / max A 1)

theorem heatLoss_pos (A : ℝ) : 0 < heatLoss A := by
  have hm : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  unfold heatLoss
  positivity

theorem heatLoss_le (A : ℝ) : heatLoss A ≤ 2 :=
  (min_le_left _ _).trans (by norm_num)

theorem heatLoss_mul (A : ℝ) : heatLoss A * A ≤ 33 / 100 := by
  have hm : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left (le_max_left A 1) (heatLoss_pos A).le).trans
    ((le_div_iff₀ hm).mp (min_le_right _ _))

def edgeReserve (A : ℝ) (l : Links) (T : ℝ) : ℝ :=
  draftLossCoeff (heatLoss A) (1 / 32) / 8 * physicalT l * physicalXi l * T ^ 2

def classCost (Δ : ℕ) (C ε : ℝ) (l : Links) (T : ℝ) : ℝ :=
  (LupinHeat.localCost (1 / 100) C + C) * ((Δ : ℝ) + 1) / sigma ε l T ^ 2

theorem edgeReserve_pos (A : ℝ) (hl : DraftLinkWindow l) (hT : 0 < T) :
    0 < edgeReserve A l T := by
  have hd : 0 < draftLossCoeff (heatLoss A) (1 / 32) :=
    LupinLoss.commonLoss_pos (heatLoss_pos A) (by norm_num) (by norm_num)
  exact mul_pos (mul_pos (mul_pos (div_pos hd (by norm_num)) hl.t_pos) hl.xi_pos)
    (pow_pos hT 2)

theorem classCost_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ classCost Δ C ε l T := by
  unfold classCost LupinHeat.localCost
  positivity

/-- A single tolerance meets all local smallness and absorption requirements. -/
theorem exists_tolerance (Δ : ℕ) {R C A M : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ R ∧ ε ≤ 1 / (1000 * ((Δ : ℝ) + 1)) ∧
      LupinHeat.localCost (1 / 100) C * ε * M ≤ draftLossCoeff (heatLoss A) (1 / 32) / 2 := by
  let L := LupinHeat.localCost (1 / 100) C
  have hL : 0 ≤ L := by unfold L LupinHeat.localCost; positivity
  let d := draftLossCoeff (heatLoss A) (1 / 32) / 2
  have hd : 0 < d := div_pos
    (LupinLoss.commonLoss_pos (heatLoss_pos A) (by norm_num) (by norm_num)) (by norm_num)
  let ε := min R (min (1 / (1000 * ((Δ : ℝ) + 1))) (d / (L * M + 1)))
  have he : 0 < ε := by unfold ε; positivity
  have hu := min_le_right R (min (1 / (1000 * ((Δ : ℝ) + 1))) (d / (L * M + 1)))
  refine ⟨ε, he, min_le_left _ _, hu.trans (min_le_left _ _), ?_⟩
  have hb : ε * (L * M + 1) ≤ d :=
    (le_div_iff₀ (by positivity)).mp (hu.trans (min_le_right _ _))
  change L * ε * M ≤ d
  linarith only [hb, he]

end Networks.Heat
