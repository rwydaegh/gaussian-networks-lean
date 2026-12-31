import Networks.CoreScore
import Networks.ExactDyadic

/-!
Rational channel coefficients and uniform energy-price windows for the
finite Gaussian comparison. The link sizes precede the choice of splits.
-/

noncomputable section

namespace Networks.Lupin

open CoreScore

def physicalR (l : Links) : ℝ := (l.noise : ℝ) ^ 2
def physicalT (l : Links) : ℝ := (l.weak : ℝ) ^ 2
def physicalXi (l : Links) : ℝ := (l.edge : ℝ) ^ 2

def gamma (l : Links) : ℝ := 3 / 2 - 9 * physicalT l / 16

def physicalC (l : Links) (p : Split) (x : ℝ) : ℝ :=
  physicalR l * ((p.a : ℝ) / x)

def physicalZ (p : Split) (x : ℝ) : ℝ := (1 - (p.a : ℝ)) / (1 - x)

def priceA (l : Links) (p : Split) (x : ℝ) : ℝ :=
  1 / (physicalR l + physicalC l p x)

def priceB (p : Split) (x : ℝ) : ℝ := 1 / (1 + physicalZ p x)

theorem physicalR_pos (l : Links) : 0 < physicalR l := by
  have hn : (0 : ℝ) < l.noise := by exact_mod_cast l.noise_pos
  exact pow_pos hn 2

theorem physicalC_div (l : Links) (p : Split) (x : ℝ) :
    physicalC l p x / physicalR l = (p.a : ℝ) / x := by
  unfold physicalC
  field_simp [(physicalR_pos l).ne']

theorem physicalC_pos (l : Links) (p : Split) {x : ℝ} (hx : 0 < x) :
    0 < physicalC l p x :=
  mul_pos (physicalR_pos l) (div_pos p.pos hx)

theorem physicalZ_pos (p : Split) {x : ℝ} (hx : x < 1) : 0 < physicalZ p x :=
  div_pos (sub_pos.mpr p.lt_one) (sub_pos.mpr hx)

theorem priceA_pos (l : Links) (p : Split) {x : ℝ} (hx : 0 < x) :
    0 < priceA l p x :=
  one_div_pos.mpr (add_pos (physicalR_pos l) (physicalC_pos l p hx))

theorem priceB_pos (p : Split) {x : ℝ} (hx : x < 1) : 0 < priceB p x :=
  one_div_pos.mpr (add_pos zero_lt_one (physicalZ_pos p hx))

theorem physicalC_eq_inv_price (l : Links) (p : Split) (x : ℝ) :
    physicalC l p x = 1 / priceA l p x - physicalR l := by
  simp [priceA]

theorem physicalZ_eq_inv_price (p : Split) (x : ℝ) :
    physicalZ p x = 1 / priceB p x - 1 := by
  simp [priceB]

structure LinkWindow (l : Links) : Prop where
  t_pos : 0 < physicalT l
  t_small : physicalT l < 1 / 100
  xi_pos : 0 < physicalXi l
  gamma_lo : 149 / 100 ≤ gamma l
  gamma_hi : gamma l ≤ 151 / 100
  r_eq : physicalR l = 1 - gamma l * physicalT l

private theorem exists_small_square {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) ^ 2 < ε := by
  obtain ⟨q, hq, hqhi⟩ := exists_rat_btwn (lt_min hε (by norm_num : (0 : ℝ) < 1))
  have hq1 := hqhi.trans_le (min_le_right ε 1)
  have hqε := hqhi.trans_le (min_le_left ε 1)
  refine ⟨q, by exact_mod_cast hq, ?_⟩
  have hsq := mul_lt_mul_of_pos_right hq1 hq
  rw [one_mul, ← pow_two] at hsq
  exact hsq.trans hqε

/-- Either cutoff can be made arbitrarily small. The bound on t may depend
on the chosen value of ξ. -/
theorem exists_links {ξmax : ℝ} {tmax : ℝ → ℝ} (hξmax : 0 < ξmax)
    (htmax : ∀ ξ, 0 < ξ → ξ < ξmax → 0 < tmax ξ) :
    ∃ l : Links, LinkWindow l ∧ physicalXi l < ξmax ∧
      physicalT l < tmax (physicalXi l) := by
  obtain ⟨e, he, hemax⟩ := exists_small_square hξmax
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have he2 := pow_pos heR 2
  obtain ⟨w, hw, hwmax⟩ :=
    exists_small_square (lt_min (htmax _ he2 hemax) (by norm_num : (0 : ℝ) < 1 / 100))
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw100 := hwmax.trans_le (min_le_right _ _)
  have hn : (0 : ℚ) < 1 - 3 * w ^ 2 / 4 := by
    have hr : (0 : ℝ) < 1 - 3 * (w : ℝ) ^ 2 / 4 := by linarith only [hw100]
    exact_mod_cast hr
  let l : Links := ⟨1 - 3 * w ^ 2 / 4, w, e, hn, hw, he⟩
  have ht : 0 < physicalT l := pow_pos hwR 2
  have hs : physicalT l < 1 / 100 := hw100
  refine ⟨l, ⟨ht, hs, he2, ?_, ?_, ?_⟩, hemax, hwmax.trans_le (min_le_left _ _)⟩
  · unfold gamma
    linarith only [hs]
  · unfold gamma
    linarith only [ht]
  · simp [l, physicalR, physicalT, gamma]
    ring

structure PriceWindow (l : Links) (p : Split) (x : ℝ) : Prop where
  activeA : |(p.a : ℝ) / x - 1| ≤ physicalT l ^ 2
  activeB : |physicalZ p x - 1| ≤ physicalT l ^ 2
  alpha : |priceA l p x - 1 / 2| ≤ 2 * physicalT l
  beta : |priceB p x - 1 / 2| ≤ physicalT l
  gap : |priceA l p x - priceB p x - gamma l * physicalT l / 2| ≤ 4 * physicalT l ^ 2

private theorem abs_div_le_of_one_le {u d M : ℝ} (hd : 1 ≤ d) (hu : |u| ≤ M) :
    |u / d| ≤ M := by
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rw [abs_div, abs_of_pos hd0]
  exact ((div_le_iff₀ hd0).mpr
    (hu.trans (le_mul_of_one_le_right ((abs_nonneg u).trans hu) hd)))

/-- The window has one upper bound on the split increment and no positive
lower bound on that increment. -/
theorem price_window (l : Links) (hl : LinkWindow l) (p : Split) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hp : x < (p.a : ℝ))
    (hpa : (p.a : ℝ) - x ≤ x * physicalT l ^ 2)
    (hpb : (p.a : ℝ) - x ≤ (1 - x) * physicalT l ^ 2) :
    PriceWindow l p x := by
  let r := physicalR l
  let t := physicalT l
  let g := gamma l
  let c : ℝ := (p.a : ℝ) / x
  let z := physicalZ p x
  have ht : 0 < t := hl.t_pos
  have hts : t < 1 / 100 := hl.t_small
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hl.gamma_lo
  have hg : g ≤ 151 / 100 := hl.gamma_hi
  have hgt : 0 < g * t := mul_pos hg0 ht
  have hgt_hi : g * t ≤ (151 / 100 : ℝ) * t := mul_le_mul_of_nonneg_right hg ht.le
  have hr_eq : r = 1 - g * t := hl.r_eq
  have hr : 9 / 10 ≤ r := by linarith only [hr_eq, hgt_hi, hts]
  have hr0 : 0 < r := by linarith only [hr]
  have hc : 1 ≤ c := by
    change 1 ≤ (p.a : ℝ) / x
    exact (le_div_iff₀ hx).mpr (by simpa only [one_mul] using hp.le)
  have hz0 : 0 < z := div_pos (sub_pos.mpr p.lt_one) (sub_pos.mpr hx1)
  have hz1 : z ≤ 1 := by
    change (1 - (p.a : ℝ)) / (1 - x) ≤ 1
    exact (div_le_iff₀ (sub_pos.mpr hx1)).mpr (by linarith only [hp])
  have ha : |c - 1| ≤ t ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hc)]
    have he : c - 1 = ((p.a : ℝ) - x) / x := by dsimp [c]; field_simp
    rw [he]
    exact (div_le_iff₀ hx).mpr (by simpa only [mul_comm] using hpa)
  have hb : |z - 1| ≤ t ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hz1)]
    have he : -(z - 1) = ((p.a : ℝ) - x) / (1 - x) := by
      dsimp [z, physicalZ]
      field_simp
      ring
    rw [he]
    exact (div_le_iff₀ (sub_pos.mpr hx1)).mpr (by simpa only [mul_comm] using hpb)
  have hrc : 0 < r + r * c := add_pos hr0 (mul_pos hr0 (zero_lt_one.trans_le hc))
  have hz : 0 < 1 + z := by linarith only [hz0]
  have hda : 1 ≤ 2 * (r + r * c) := by
    have hprod := mul_le_mul_of_nonneg_left hc hr0.le
    linarith only [hr, hprod]
  have hdb : 1 ≤ 2 * (1 + z) := by linarith only [hz0]
  have hea : priceA l p x - 1 / (2 * r) = (1 - c) / (2 * (r + r * c)) := by
    change 1 / (r + r * c) - 1 / (2 * r) = _
    field_simp
    ring
  have heb : priceB p x - 1 / 2 = (1 - z) / (2 * (1 + z)) := by
    change 1 / (1 + z) - 1 / 2 = _
    field_simp
    ring
  have hα : |priceA l p x - 1 / (2 * r)| ≤ t ^ 2 := by
    rw [hea]
    exact abs_div_le_of_one_le hda (by simpa only [abs_sub_comm] using ha)
  have hβ : |priceB p x - 1 / 2| ≤ t ^ 2 := by
    rw [heb]
    exact abs_div_le_of_one_le hdb (by simpa only [abs_sub_comm] using hb)
  have her : 1 / (2 * r) - 1 / 2 = g * t / (2 * r) := by
    field_simp
    linarith only [hr_eq]
  have hα₁ : |1 / (2 * r) - 1 / 2| ≤ t := by
    rw [her, abs_of_pos (div_pos hgt (by positivity))]
    apply (div_le_iff₀ (show 0 < 2 * r by positivity)).mpr
    have hscale : g ≤ 2 * r := by linarith only [hr, hg]
    simpa only [mul_comm t] using mul_le_mul_of_nonneg_right hscale ht.le
  have hrem : 1 / (2 * r) - 1 / 2 - g * t / 2 = (g * t) ^ 2 / (2 * r) := by
    rw [her]
    field_simp
    rw [hr_eq]
    ring
  have hα₂ : |1 / (2 * r) - 1 / 2 - g * t / 2| ≤ 2 * t ^ 2 := by
    rw [hrem, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    apply (div_le_iff₀ (show 0 < 2 * r by positivity)).mpr
    have hg2 : g ^ 2 ≤ 3 := by
      have hh := mul_nonneg (sub_nonneg.mpr hg) hg0.le
      nlinarith only [hh, hg]
    have hscale : g ^ 2 ≤ 2 * (2 * r) := by linarith only [hg2, hr]
    calc
      (g * t) ^ 2 = g ^ 2 * t ^ 2 := by ring
      _ ≤ (2 * (2 * r)) * t ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg t)
      _ = 2 * t ^ 2 * (2 * r) := by ring
  have ht2 : t ^ 2 ≤ t := by
    have hm := mul_nonneg ht.le (show 0 ≤ 1 - t by linarith only [hts])
    nlinarith only [hm]
  have ha₁ := abs_le.mp hα
  have ha₂ := abs_le.mp hα₁
  have ha₃ := abs_le.mp hα₂
  have hb₁ := abs_le.mp hβ
  refine ⟨ha, hb, ?_, hβ.trans ht2, ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [ha₁.1, ha₁.2, ha₂.1, ha₂.2, ht2]
  · apply abs_le.mpr
    constructor <;> linarith only [ha₁.1, ha₁.2, ha₃.1, ha₃.2, hb₁.1, hb₁.2]

/-- A common window for two target ranks, chosen before either split. -/
theorem exists_price_window (l : Links) (hl : LinkWindow l) {x y : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ a : Split, x < (a.a : ℝ) → (a.a : ℝ) < x + δ → PriceWindow l a x) ∧
      (∀ b : Split, y < (b.a : ℝ) → (b.a : ℝ) < y + δ → PriceWindow l b y) := by
  let d := min (min x (1 - x)) (min y (1 - y))
  have hd : 0 < d := lt_min (lt_min hx (sub_pos.mpr hx1)) (lt_min hy (sub_pos.mpr hy1))
  let δ := d * physicalT l ^ 2
  have hδ : 0 < δ := mul_pos hd (pow_pos hl.t_pos 2)
  have bound (p : Split) {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
      (hdv : d ≤ v) (hdv1 : d ≤ 1 - v) (hp : v < (p.a : ℝ))
      (hpδ : (p.a : ℝ) < v + δ) : PriceWindow l p v := by
    have hpd : (p.a : ℝ) - v ≤ δ := by linarith only [hpδ]
    exact price_window l hl p hv hv1 hp
      (hpd.trans (mul_le_mul_of_nonneg_right hdv (sq_nonneg _)))
      (hpd.trans (mul_le_mul_of_nonneg_right hdv1 (sq_nonneg _)))
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro a ha ha'
    exact bound a hx hx1 ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) ha ha'
  · intro b hb hb'
    exact bound b hy hy1 ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) hb hb'

theorem exists_rank_price_window (l : Links) (hl : LinkWindow l) {N : ℕ}
    (hN : 1 < N) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ a : Split, 1 / (N : ℝ) < (a.a : ℝ) → (a.a : ℝ) < 1 / (N : ℝ) + δ →
        PriceWindow l a (1 / (N : ℝ))) ∧
      (∀ b : Split, u / (N : ℝ) < (b.a : ℝ) → (b.a : ℝ) < u / (N : ℝ) + δ →
        PriceWindow l b (u / (N : ℝ))) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  exact exists_price_window l hl (one_div_pos.mpr hn0) ((div_lt_one hn0).mpr hn)
    (div_pos hu hn0) ((div_lt_one hn0).mpr (hu1.trans hn))

/-- The restored physical energy prices give exactly the affine pair
reward used by the projection comparison in doubled nats. -/
theorem restore_prices (l : Links) (p : Split) {x : ℝ}
    (hx : 0 < x) (y : ℝ) :
    pair p x y = y * phi (physicalC l p x / physicalR l) + (1 - y) * phi (physicalZ p x) +
      (priceA l p x * (physicalR l * (p.a : ℝ)) + priceB p x * (1 - (p.a : ℝ))) := by
  rw [physicalC_div]
  have hr := physicalR_pos l
  have hc : 0 < (p.a : ℝ) / x := div_pos p.pos hx
  have hd : 0 < 1 + (p.a : ℝ) / x := by linarith only [hc]
  have hpriceA : priceA l p x * (physicalR l * (p.a : ℝ)) =
      (p.a : ℝ) / (1 + (p.a : ℝ) / x) := by
    unfold priceA physicalC
    rw [show physicalR l + physicalR l * ((p.a : ℝ) / x) =
      physicalR l * (1 + (p.a : ℝ) / x) by ring]
    field_simp
  have hpriceB : priceB p x * (1 - (p.a : ℝ)) =
      (1 - (p.a : ℝ)) / (1 + physicalZ p x) := by
    unfold priceB
    rw [one_div_mul_eq_div]
  rw [hpriceA, hpriceB]
  unfold pair physicalZ
  ring

/-- The noise deficit in the small-SNR comparison in the capacity draft. -/
def draftGamma (l : Links) : ℝ := (1 - physicalR l) / physicalT l

structure DraftLinkWindow (l : Links) : Prop where
  t_pos : 0 < physicalT l
  t_small : physicalT l < 1 / 100
  xi_pos : 0 < physicalXi l
  gamma_lo : 49 / 100 ≤ draftGamma l
  gamma_hi : draftGamma l ≤ 51 / 100

theorem DraftLinkWindow.r_eq {l : Links} (hl : DraftLinkWindow l) :
    physicalR l = 1 - draftGamma l * physicalT l := by
  rw [draftGamma, div_mul_cancel₀ _ hl.t_pos.ne']
  ring

/-- Positive dyadic squares meet any open positive interval. -/
private theorem exists_dyadic_square_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ w : ℚ, Exact.PosDyadic w ∧ a < (w : ℝ) ^ 2 ∧ (w : ℝ) ^ 2 < b := by
  have hb : 0 ≤ b := ha.trans hab.le
  obtain ⟨w, hwdy, hwlo, hwhi⟩ := Exact.exists_posDyadic_between (Real.sqrt_nonneg a)
    ((Real.sqrt_lt_sqrt_iff ha).mpr hab)
  have hw : (0 : ℝ) < w := (Real.sqrt_nonneg a).trans_lt hwlo
  refine ⟨w, hwdy, ?_, ?_⟩
  · rw [← Real.sq_sqrt ha]
    nlinarith only [mul_pos (sub_pos.mpr hwlo)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hw)]
  · rw [← Real.sq_sqrt hb]
    nlinarith only [mul_pos (sub_pos.mpr hwhi)
      (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg b) hw)]

theorem exists_dyadic_draft_links {ξmax : ℝ} {tmax : ℝ → ℝ} (hξmax : 0 < ξmax)
    (htmax : ∀ ξ, 0 < ξ → ξ < ξmax → 0 < tmax ξ) :
    ∃ l : Links, DraftLinkWindow l ∧ physicalXi l < ξmax ∧
      physicalT l < tmax (physicalXi l) ∧
      Exact.PosDyadic l.noise ∧ Exact.PosDyadic l.weak ∧ Exact.PosDyadic l.edge := by
  obtain ⟨e, he, he2, hemax⟩ := exists_dyadic_square_between (le_refl 0) hξmax
  obtain ⟨w, hw, hw2, hwmax⟩ := exists_dyadic_square_between (le_refl 0)
    (lt_min (htmax _ he2 hemax) (by norm_num : (0 : ℝ) < 1 / 100))
  let t := (w : ℝ) ^ 2
  have ht : 0 < t := hw2
  have hts : t < 1 / 100 := hwmax.trans_le (min_le_right _ _)
  have hlo : 0 ≤ 1 - 51 / 100 * t := by linarith only [hts]
  have hhi : 1 - 51 / 100 * t < 1 - 49 / 100 * t := by linarith only [ht]
  obtain ⟨r, hr, hrlo, hrhi⟩ := exists_dyadic_square_between hlo hhi
  let l : Links := ⟨r, w, e, hr.1, hw.1, he.1⟩
  have hlT : physicalT l = t := rfl
  refine ⟨l, ⟨ht, hts, he2, ?_, ?_⟩, hemax,
    hwmax.trans_le (min_le_left _ _), hr, hw, he⟩
  · rw [draftGamma, hlT, le_div_iff₀ ht]
    change 49 / 100 * t ≤ 1 - (r : ℝ) ^ 2
    linarith only [hrhi]
  · rw [draftGamma, hlT, div_le_iff₀ ht]
    change 1 - (r : ℝ) ^ 2 ≤ 51 / 100 * t
    linarith only [hrlo]

theorem exists_draft_links {ξmax : ℝ} {tmax : ℝ → ℝ} (hξmax : 0 < ξmax)
    (htmax : ∀ ξ, 0 < ξ → ξ < ξmax → 0 < tmax ξ) :
    ∃ l : Links, DraftLinkWindow l ∧ physicalXi l < ξmax ∧
      physicalT l < tmax (physicalXi l) := by
  obtain ⟨l, hl, hξ, ht, _⟩ := exists_dyadic_draft_links hξmax htmax
  exact ⟨l, hl, hξ, ht⟩

/-- Independent gain roots for the two power budgets. Both are normalized
by the first receiver's noise standard deviation. -/
structure DraftPower where
  first : ℚ
  second : ℚ
  first_pos : 0 < first
  second_pos : 0 < second

def draftPowerA (l : Links) (p : DraftPower) : ℝ :=
  physicalR l * (p.first : ℝ) ^ 2

def draftPowerB (l : Links) (p : DraftPower) : ℝ :=
  physicalR l * (p.second : ℝ) ^ 2

def draftFirstSNR (p : DraftPower) (x : ℝ) : ℝ := (p.first : ℝ) ^ 2 / x
def draftSecondSNR (l : Links) (p : DraftPower) (x : ℝ) : ℝ :=
  draftPowerB l p / (1 - x)

def draftPriceA (l : Links) (p : DraftPower) (x : ℝ) : ℝ :=
  1 / (physicalR l * (1 + draftFirstSNR p x))

def draftPriceB (l : Links) (p : DraftPower) (x : ℝ) : ℝ :=
  1 / (1 + draftSecondSNR l p x)

structure DraftPriceWindow (l : Links) (p : DraftPower) (x T : ℝ) : Prop where
  snr_pos : 0 < T
  snr_small : T ≤ 1 / 100
  activeA : |draftFirstSNR p x - T| ≤ physicalT l ^ 2 * T
  activeB : |draftSecondSNR l p x - T| ≤ physicalT l ^ 2 * T

theorem exists_dyadic_draft_power_in (l : Links) {x u₀ u₁ v₀ v₁ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hu : 0 ≤ u₀) (hu' : u₀ < u₁)
    (hv : 0 ≤ v₀) (hv' : v₀ < v₁) :
    ∃ p : DraftPower, u₀ < draftFirstSNR p x ∧ draftFirstSNR p x < u₁ ∧
      v₀ < draftSecondSNR l p x ∧ draftSecondSNR l p x < v₁ ∧
      Exact.PosDyadic p.first ∧ Exact.PosDyadic p.second := by
  have hy : 0 < 1 - x := sub_pos.mpr hx1
  have hr := physicalR_pos l
  let k := (1 - x) / physicalR l
  have hk : 0 < k := div_pos hy hr
  obtain ⟨b, hb, hb₀, hb₁⟩ :=
    exists_dyadic_square_between (mul_nonneg hu hx.le) (mul_lt_mul_of_pos_right hu' hx)
  obtain ⟨w, hw, hw₀, hw₁⟩ :=
    exists_dyadic_square_between (mul_nonneg hv hk.le) (mul_lt_mul_of_pos_right hv' hk)
  let p : DraftPower := ⟨b, w, hb.1, hw.1⟩
  have he : draftSecondSNR l p x = (w : ℝ) ^ 2 / k := by
    simp only [p, draftSecondSNR, draftPowerB, k]
    field_simp [hr.ne', hy.ne']
  refine ⟨p, (lt_div_iff₀ hx).mpr hb₀, (div_lt_iff₀ hx).mpr ?_, ?_, ?_, hb, hw⟩
  · simpa only [mul_comm] using hb₁
  · rw [he]
    exact (lt_div_iff₀ hk).mpr hw₀
  · rw [he]
    exact (div_lt_iff₀ hk).mpr (by simpa only [mul_comm] using hw₁)

theorem exists_draft_power_in (l : Links) {x u₀ u₁ v₀ v₁ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hu : 0 ≤ u₀) (hu' : u₀ < u₁)
    (hv : 0 ≤ v₀) (hv' : v₀ < v₁) :
    ∃ p : DraftPower, u₀ < draftFirstSNR p x ∧ draftFirstSNR p x < u₁ ∧
      v₀ < draftSecondSNR l p x ∧ draftSecondSNR l p x < v₁ := by
  obtain ⟨p, ha, ha', hb, hb', _⟩ := exists_dyadic_draft_power_in l hx hx1 hu hu' hv hv'
  exact ⟨p, ha, ha', hb, hb'⟩

theorem exists_draft_price_window (l : Links) (hl : DraftLinkWindow l) {x T : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hT : 0 < T) (hT1 : T ≤ 1 / 100) :
    ∃ p : DraftPower, DraftPriceWindow l p x T := by
  have hd : 0 < physicalT l ^ 2 * T := mul_pos (pow_pos hl.t_pos 2) hT
  obtain ⟨p, hu₀, hu₁, hv₀, hv₁⟩ := exists_draft_power_in l hx hx1 hT.le
    (lt_add_of_pos_right T hd) hT.le (lt_add_of_pos_right T hd)
  exact ⟨p, hT, hT1, abs_le.mpr ⟨by linarith only [hu₀, hd], by linarith only [hu₁]⟩,
    abs_le.mpr ⟨by linarith only [hv₀, hd], by linarith only [hv₁]⟩⟩

/-- The positive rank advantage can be made arbitrarily small while
the active ratios stay inside the common small-SNR window. -/
theorem exists_draft_calibration (l : Links) (hl : DraftLinkWindow l) {x T ε : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hT : 0 < T) (hT1 : T ≤ 1 / 100) (hε : 0 < ε) :
    ∃ p : DraftPower, DraftPriceWindow l p x T ∧
      0 < phi (draftFirstSNR p x) - phi (draftSecondSNR l p x) ∧
      phi (draftFirstSNR p x) - phi (draftSecondSNR l p x) < ε ∧
      Exact.PosDyadic p.first ∧ Exact.PosDyadic p.second := by
  have hc : ContinuousAt phi T := (phi_hasDerivAt (by linarith only [hT])).continuousAt
  obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  let δ := min (T / 2) (min d (physicalT l ^ 2 * T))
  have hδ : 0 < δ := lt_min (half_pos hT) (lt_min hd (mul_pos (pow_pos hl.t_pos 2) hT))
  have hδT : δ ≤ T / 2 := min_le_left _ _
  have hδd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδw : δ ≤ physicalT l ^ 2 * T := (min_le_right _ _).trans (min_le_right _ _)
  have hv : 0 ≤ T - δ := by linarith only [hδT, hT]
  obtain ⟨p, hu₀, hu₁, hv₀, hv₁, hpA, hpB⟩ := exists_dyadic_draft_power_in l hx hx1 hT.le
    (lt_add_of_pos_right T hδ) hv (sub_lt_self T hδ)
  have hu : |draftFirstSNR p x - T| < δ :=
    abs_lt.mpr ⟨by linarith only [hu₀, hδ], by linarith only [hu₁]⟩
  have hv' : |draftSecondSNR l p x - T| < δ :=
    abs_lt.mpr ⟨by linarith only [hv₀], by linarith only [hv₁, hδ]⟩
  have hφu := hclose (show dist (draftFirstSNR p x) T < d by
    rw [Real.dist_eq]
    exact hu.trans_le hδd)
  have hφv := hclose (show dist (draftSecondSNR l p x) T < d by
    rw [Real.dist_eq]
    exact hv'.trans_le hδd)
  rw [Real.dist_eq] at hφu hφv
  refine ⟨p, ⟨hT, hT1, hu.le.trans hδw, hv'.le.trans hδw⟩, ?_, ?_, hpA, hpB⟩
  · exact sub_pos.mpr (phi_strictMonoOn (show 0 < draftSecondSNR l p x from hv.trans_lt hv₀)
      (show 0 < draftFirstSNR p x from hT.trans hu₀) (hv₁.trans hu₀))
  · linarith only [(abs_lt.mp hφu).2, (abs_lt.mp hφv).1]

/-- The two restored energy prices and the value at the chosen ranks.
Both expressions use doubled nats. -/
def draftPair (l : Links) (p : DraftPower) (x y : ℝ) : ℝ :=
  y * phi (draftFirstSNR p x) + (1 - y) * phi (draftSecondSNR l p x) +
  draftPriceA l p x * draftPowerA l p + draftPriceB l p x * draftPowerB l p

def draftRankRate (l : Links) (p : DraftPower) (x : ℝ) : ℝ :=
  x * Real.log (1 + draftFirstSNR p x) + (1 - x) * Real.log (1 + draftSecondSNR l p x)

theorem draft_pair_eq (l : Links) (p : DraftPower) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (y : ℝ) :
    draftPair l p x y = draftRankRate l p x +
      (phi (draftFirstSNR p x) - phi (draftSecondSNR l p x)) * (y - x) := by
  have hr := physicalR_pos l
  have hy := sub_pos.mpr hx1
  have hpa : draftPowerA l p = physicalR l * x * draftFirstSNR p x := by
    unfold draftPowerA draftFirstSNR
    field_simp
  have hpb : draftPowerB l p = (1 - x) * draftSecondSNR l p x := by
    unfold draftSecondSNR
    field_simp
  have hA : draftPriceA l p x * draftPowerA l p =
      x * (draftFirstSNR p x / (1 + draftFirstSNR p x)) := by
    have hd : 0 < 1 + draftFirstSNR p x := by
      unfold draftFirstSNR
      positivity
    rw [hpa, draftPriceA]
    field_simp
  have hB : draftPriceB l p x * draftPowerB l p =
      (1 - x) * (draftSecondSNR l p x / (1 + draftSecondSNR l p x)) := by
    have hd : 0 < 1 + draftSecondSNR l p x := by
      unfold draftSecondSNR draftPowerB
      positivity
    rw [hpb, draftPriceB]
    field_simp
  rw [draftPair, hA, hB]
  unfold draftRankRate phi
  ring


private theorem posDyadic_mul {a b : ℚ} (ha : Exact.PosDyadic a) (hb : Exact.PosDyadic b) :
    Exact.PosDyadic (a * b) := by
  obtain ⟨ha, m, n, rfl⟩ := ha
  obtain ⟨hb, j, k, rfl⟩ := hb
  refine ⟨mul_pos ha hb, m * j, n + k, ?_⟩
  rw [Nat.cast_mul, pow_add, div_mul_div_comm]

/-- The nonzero gains in the white-noise normalization of the draft.
For an incoming edge the gain uses the sending vertex's first root. -/
theorem draft_normalized_gains_dyadic (l : Links) (p : DraftPower)
    (hr : Exact.PosDyadic l.noise) (ht : Exact.PosDyadic l.weak) (hξ : Exact.PosDyadic l.edge)
    (ha : Exact.PosDyadic p.first) (hb : Exact.PosDyadic p.second) :
    Exact.PosDyadic p.first ∧ Exact.PosDyadic (l.weak * p.second) ∧
      Exact.PosDyadic (l.weak * l.edge * p.first) ∧ Exact.PosDyadic (l.noise * p.first) ∧
      Exact.PosDyadic (l.noise * p.second) :=
  ⟨ha, posDyadic_mul ht hb, posDyadic_mul (posDyadic_mul ht hξ) ha,
    posDyadic_mul hr ha, posDyadic_mul hr hb⟩

theorem draft_normalized_gains_lt_one (l : Links) (hl : DraftLinkWindow l)
    (hξ : physicalXi l ≤ 1) (p : DraftPower) {x T : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hp : DraftPriceWindow l p x T) :
    p.first < 1 ∧ l.weak * p.second < 1 ∧ l.weak * l.edge * p.first < 1 ∧
      l.noise * p.first < 1 ∧ l.noise * p.second < 1 := by
  have hn : (0 : ℝ) < l.noise := by exact_mod_cast l.noise_pos
  have ht : (0 : ℝ) < l.weak := by exact_mod_cast l.weak_pos
  have he : (0 : ℝ) < l.edge := by exact_mod_cast l.edge_pos
  have ha : (0 : ℝ) < p.first := by exact_mod_cast p.first_pos
  have hb : (0 : ℝ) < p.second := by exact_mod_cast p.second_pos
  have hγ : 0 < draftGamma l := lt_of_lt_of_le (by norm_num) hl.gamma_lo
  have hr1 : physicalR l < 1 := by
    rw [hl.r_eq]
    exact sub_lt_self _ (mul_pos hγ hl.t_pos)
  have hrlo : 1 / 2 < physicalR l := by
    have hm := mul_le_mul_of_nonneg_right hl.gamma_hi hl.t_pos.le
    linarith only [hl.r_eq, hm, hl.t_small]
  have hw1 : l.weak < 1 := by
    exact_mod_cast ((sq_lt_sq₀ ht.le zero_le_one).mp
      (show (l.weak : ℝ) ^ 2 < (1 : ℝ) ^ 2 by
        exact (show physicalT l < 1 / 100 from hl.t_small).trans
          (by norm_num : (1 / 100 : ℝ) < (1 : ℝ) ^ 2)))
  have hn1 : l.noise < 1 := by
    exact_mod_cast ((sq_lt_sq₀ hn.le zero_le_one).mp
      (show (l.noise : ℝ) ^ 2 < (1 : ℝ) ^ 2 by simpa [physicalR] using hr1))
  have he1 : l.edge ≤ 1 := by
    exact_mod_cast ((sq_le_sq₀ he.le zero_le_one).mp
      (show (l.edge : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 by simpa [physicalXi] using hξ))
  let t := physicalT l
  have ht2 : t ^ 2 ≤ 1 := by
    have ht1 : t ≤ 1 := hl.t_small.le.trans (by norm_num)
    simpa using (sq_le_sq₀ hl.t_pos.le zero_le_one).mpr ht1
  have hsmall : t ^ 2 * T ≤ T := by
    simpa using mul_le_mul_of_nonneg_right ht2 hp.snr_pos.le
  have hu : draftFirstSNR p x ≤ 1 / 50 :=
    by linarith only [(abs_le.mp hp.activeA).2, hsmall, hp.snr_small]
  have hv : draftSecondSNR l p x ≤ 1 / 50 :=
    by linarith only [(abs_le.mp hp.activeB).2, hsmall, hp.snr_small]
  have ha2 := (div_le_iff₀ hx).mp hu
  have hb2 := (div_le_iff₀ (sub_pos.mpr hx1)).mp hv
  have ha1 : p.first < 1 := by
    exact_mod_cast ((sq_lt_sq₀ ha.le zero_le_one).mp
      (show (p.first : ℝ) ^ 2 < (1 : ℝ) ^ 2 by linarith only [ha2, hx1]))
  have hb1 : p.second < 1 := by
    have hbr : physicalR l * (p.second : ℝ) ^ 2 < physicalR l := by
      change physicalR l * (p.second : ℝ) ^ 2 ≤ (1 / 50 : ℝ) * (1 - x) at hb2
      linarith only [hb2, hrlo, hx]
    have hsq : (p.second : ℝ) ^ 2 < (1 : ℝ) ^ 2 := by
      have hh := (mul_lt_mul_iff_right₀ (physicalR_pos l)).mp
        (show physicalR l * (p.second : ℝ) ^ 2 < physicalR l * 1 by
          simpa only [mul_one] using hbr)
      simpa using hh
    exact_mod_cast ((sq_lt_sq₀ hb.le zero_le_one).mp hsq)
  have hweakEdge : l.weak * l.edge ≤ 1 := by
    simpa using mul_le_mul hw1.le he1 l.edge_pos.le (show (0 : ℚ) ≤ 1 by norm_num)
  have product_bound {a b : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b < 1) :
      a * b < 1 := by
    have hab := mul_le_mul_of_nonneg_right ha hb
    rw [one_mul] at hab
    exact hab.trans_lt hb1
  exact ⟨ha1, product_bound hw1.le p.second_pos.le hb1,
    product_bound hweakEdge p.first_pos.le ha1, product_bound hn1.le p.first_pos.le ha1,
    product_bound hn1.le p.second_pos.le hb1⟩

end Networks.Lupin
