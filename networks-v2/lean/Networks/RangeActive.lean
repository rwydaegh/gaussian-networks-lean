import Networks.RangePriced

/-! Control of both active signal levels at the selected height. -/
noncomputable section
namespace Networks.Range
open Filter Set

variable {L n : ℕ} {r T ρ : ℝ} {q : GridIndex}

def centerRate (L n : ℕ) (r T : ℝ) (o : Contact) : ℝ :=
  oldRate L n r o + 9 * L * (Real.log (1 + T) / 2)

def JointGood (L : ℕ) (r T ρ : ℝ) (q : GridIndex)
    (x : Fin 8 → Contact) (y : Contact) : Prop :=
  (∀ i, (x i).Good r T ρ (Contact.horizontalRank L q i)
    (gridMu q.1.1 * (gridIndexPoint q i / 16)) ((gridMu q.1.1)^8)) ∧
  y.Good r T ρ (Contact.verticalRank L q) (gridMu q.1.1) ((gridMu q.1.1)^8)

theorem topRank_eq (L : ℕ) (q : GridIndex) :
    topRank L q = Contact.verticalRank L q + (gridMu q.1.1)^5 / (3 * L) * programTop q := by
  simp only [topRank, Contact.verticalRank, gridSegmentPoint, gridEpsilon]
  ring

theorem assembled_rate (L n : ℕ) (r : ℝ) (o : Contact) (q : GridIndex)
    (x : Fin 8 → Contact) (y : Contact) :
    (Contact.assembled L q r (oldRate L n r o) x y).rate L q.1.1 (programTop q) =
      gridSum L n r o q x y := by
  simp only [Vertical.rate,Vertical.rank,Contact.assembled,gridSum,topRank_eq,
    Contact.rate,mul_add,add_assoc]

theorem rank_margin (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/4)) :
    Contact.margin L ≤ x / (3 * L) ∧ x / (3 * L) + 1 / (3 * L) ≤ 1 - Contact.margin L := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp : (0 : ℝ) < L := by positivity
  unfold Contact.margin
  constructor
  · field_simp
    linarith [hx.1]
  · field_simp
    linarith [hx.2]

theorem rank_interval (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (1/2 : ℝ) (3/4)) :
    x / (3 * L) ∈ Ioo (0 : ℝ) 1 := by
  have ha : 0 < Contact.margin L := by unfold Contact.margin; positivity
  obtain ⟨hl,hu⟩ := rank_margin hL hx
  exact ⟨ha.trans_le hl, by linarith [show 0 < 1 / (3 * (L : ℝ)) by positivity]⟩

theorem vertical_bounds (hL : 0 < L) (q : GridIndex) (v : Vertical)
    (hw : v.w = Contact.verticalRank L q) :
    Contact.margin L ≤ v.w ∧ v.rank L q.1.1 1 ≤ 1 - Contact.margin L := by
  obtain ⟨hl,hu⟩ := rank_margin hL (Contact.base_height q)
  have hμ1 : gridMu q.1.1 ≤ 1 := by
    simpa [gridMu] using gridMu_antitone (Nat.zero_le q.1.1)
  have hpow := pow_le_one₀ (gridMu_pos _).le hμ1 (n := 5)
  rw [hw]
  refine ⟨hl,le_trans ?_ hu⟩
  simp only [Vertical.rank,hw,Contact.verticalRank,mul_one]
  exact add_le_add_right (div_le_div_of_nonneg_right hpow (by positivity)) _

theorem JointGood.nominal {x : Fin 8 → Contact} {y : Contact}
    (h : JointGood L r T ρ q x y) (hL : 0 < L) (hr : 0 < r) (old : ℝ) :
    (Contact.assembled L q r old x y).Nominal L q.1.1 (Contact.margin L) (9 * L)
      (old + 9 * L * (Real.log (1+T)/2)) := by
  obtain ⟨hl,hu⟩ := vertical_bounds hL q (Contact.assembled L q r old x y) rfl
  refine ⟨pow_pos h.2.1 _,mul_pos hr (pow_pos h.2.2.1 _),hl,hu,h.2.2.2.2.2.2.le,?_⟩
  let f (i : Fin 8) := (x i).rate r (Contact.horizontalRank L q i)
  let t := Real.log (1+T)/2
  let ε := (gridMu q.1.1)^8
  have he : |(∑ i, f i) - 8*t| ≤ 8*ε := by
    calc
      _ = |∑ i, (f i - t)| := by simp [Finset.sum_sub_distrib]
      _ ≤ ∑ i, |f i - t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 8, ε := Finset.sum_le_sum fun i _ => (h.1 i).2.2.2.2.1.le
      _ = _ := by simp
  have hr' : (Contact.assembled L q r old x y).rate L q.1.1 0 =
      old + L * (∑ i, f i) + L * y.rate r (Contact.verticalRank L q) := by
    simp [Vertical.rate,Vertical.rank,Contact.assembled,f,Contact.rate]
  rw [hr']
  change |old + L * (∑ i, f i) + L * y.rate r (Contact.verticalRank L q) -
    (old + 9 * L * t)| ≤ _
  rw [show old + L * (∑ i, f i) + L * y.rate r (Contact.verticalRank L q) -
      (old + 9 * L * t) = L * (((∑ i, f i) - 8*t) +
        (y.rate r (Contact.verticalRank L q) - t)) by ring, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he h.2.2.2.2.2.1.le))
    (Nat.cast_nonneg L)).trans ?_
  unfold ε
  exact le_of_eq (by ring)

private theorem active_move {a P x y d : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hx' : x ≤ 1) (hy : a ≤ y) (hρ : 0 < ρ) (ht : 0 < T)
    (hd : |x - y| ≤ d) (hd' : T * d < ρ * a / 2)
    (h : |P / x - T| < ρ * a / 2) : |P / y - T| < ρ := by
  have hy' := ha.trans_le hy
  rw [div_sub' hy'.ne',abs_div,abs_of_pos hy',div_lt_iff₀ hy']
  have he : P - y * T = (P / x - T) * x + T * (x - y) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hx]
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) hx').trans h.le
  have h2 := (mul_le_mul_of_nonneg_left hd ht.le).trans_lt hd'
  linarith [mul_le_mul_of_nonneg_left hy hρ.le]

theorem JointGood.active {x : Fin 8 → Contact} {y : Contact}
    (h : JointGood L r T (ρ * Contact.margin L / 2) q x y)
    (hL : 0 < L) (ht : 0 < T) (hρ : 0 < ρ)
    (hd : T * (gridMu q.1.1)^5 < ρ * Contact.margin L / 2) :
    (∀ i, (x i).Active r T ρ (Contact.horizontalRank L q i)) ∧ y.Active r T ρ (topRank L q) := by
  let v : Vertical := Contact.assembled L q r 0 x y
  have hv : v.w = Contact.verticalRank L q := rfl
  have hz : v.rank L q.1.1 (programTop q) = topRank L q := (topRank_eq L q).symm
  obtain ⟨hl,hu⟩ := vertical_bounds hL q v hv
  obtain ⟨hw,hw',hd'⟩ := Vertical.rank_change (v := v) (h := q.1.1) hL
    (show programTop q ∈ Icc (0 : ℝ) 1 from height_mem_Icc _ _)
  rw [hz] at hw hw' hd'
  have ha : 0 < Contact.margin L := by unfold Contact.margin; positivity
  have ha' : Contact.margin L ≤ 1 := by linarith
  have hlo := hl.trans hw
  have hhi := hw'.trans hu
  have hε : ρ * Contact.margin L / 2 ≤ ρ := by
    linarith [mul_le_mul_of_nonneg_left ha' hρ.le]
  constructor
  · intro i
    obtain ⟨hb,hc,h1,h2,_⟩ := h.1 i
    exact ⟨hb,hc,h1.trans_le hε,h2.trans_le hε⟩
  obtain ⟨hb,hc,h1,h2,_⟩ := h.2
  rw [← hv] at h1 h2
  refine ⟨hb,hc,active_move ha (ha.trans_le hl) (by linarith) hlo hρ ht ?_ hd h1,
    active_move ha (by linarith) (by linarith) (by linarith) hρ ht ?_ hd h2⟩
  · rwa [abs_of_nonpos (by linarith : v.w - topRank L q ≤ 0), neg_sub]
  · rwa [show 1 - v.w - (1 - topRank L q) = topRank L q - v.w by ring,
      abs_of_nonneg (sub_nonneg.mpr hw)]

end Networks.Range

