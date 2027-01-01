import Networks.ExactDyadic
import Networks.GapOperational
import Networks.GapDecision

/-! Choose the two gate gains once, and compute the corresponding benchmark
uniformly from the number of vertices. -/

noncomputable section

namespace Networks.GapCore

variable {J T : Type} [Fintype J] [Fintype T]

def pairedTarget (l : Links) (b : Bool) : ℝ :=
  CoreScore.isolatedRate (directGain l b) (slotRank T b)

omit [Fintype J] in
theorem pairedTarget_bounds (hT : 1 < Fintype.card T) {l : Links}
    (hg : ∀ b, directGain l b ≠ 0)
    (hsmall : ∀ b, (directGain l b : ℝ)^2 ≤ slotRank T b) (b : Bool) :
    0 < pairedTarget (T := T) l b ∧ pairedTarget (T := T) l b < Real.log 2 / 2 := by
  have hcard : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hw : 0 < slotRank T b ∧ slotRank T b < 1 := by
    have hpos := zero_lt_one.trans hcard
    have hρ := div_pos zero_lt_one hpos
    have hρ' := (div_lt_one hpos).mpr hcard
    cases b
    · exact ⟨hρ,hρ'⟩
    · exact ⟨sub_pos.mpr hρ', sub_lt_self _ hρ⟩
  have hs : (0 : ℝ) < (directGain l b : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hg b)
  have hs' := div_pos hs hw.1
  have hl := Real.log_pos (show 1 < 1 + (directGain l b : ℝ)^2 / slotRank T b by linarith)
  have hb : Real.log (1 + (directGain l b : ℝ)^2 / slotRank T b) ≤ Real.log 2 := by
    apply Real.log_le_log (by linarith)
    linarith [(div_le_one hw.1).mpr (hsmall b)]
  unfold pairedTarget CoreScore.isolatedRate
  constructor
  · exact div_pos (mul_pos hw.1 hl) (by norm_num)
  · apply (div_lt_div_iff_of_pos_right (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left hb hw.1.le).trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hw.2 (Real.log_pos one_lt_two))

omit [Fintype J] [Fintype T] in
/-- A strictly smaller rate within the requested margin, implemented by a
positive dyadic gain below one. -/
theorem exists_gate_gain {c θ : ℝ} (hc : 0 < c) (hc' : c < Real.log 2 / 2) (hθ : 0 < θ) :
    ∃ h : ℚ, Exact.PosDyadic h ∧ h < 1 ∧ c - θ < Gap.gateRate (h : ℝ) ∧ Gap.gateRate (h : ℝ) < c := by
  obtain ⟨h,hh,hlo,hhi⟩ := Exact.exists_posDyadic_D_between (x := max 0 (c-θ)) (y := c)
    (le_max_left _ _) (max_lt hc (sub_lt_self _ hθ))
  change max 0 (c-θ) < Gap.gateRate (h : ℝ) at hlo
  change Gap.gateRate (h : ℝ) < c at hhi
  refine ⟨h, hh, ?_, (le_max_right _ _).trans_lt hlo, hhi⟩
  by_contra! hlarge
  have hg : (1 : ℝ) ≤ h := by exact_mod_cast hlarge
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 1 + (h : ℝ)^2 by nlinarith)
  unfold Gap.gateRate at hhi
  linarith only [hhi,hc',hlog]

omit [Fintype J] in
theorem exists_pair_gains (l : Links) {θ : ℝ} (hθ : 0 < θ)
    (hTarget : ∀ b, 0 < pairedTarget (T := T) l b ∧ pairedTarget (T := T) l b < Real.log 2 / 2) :
    ∃ h : Bool → ℚ, ∀ b, Exact.PosDyadic (h b) ∧ h b < 1 ∧
      pairedTarget (T := T) l b - θ < Gap.gateRate (h b : ℝ) ∧
      Gap.gateRate (h b : ℝ) < pairedTarget (T := T) l b := by
  choose h hs using fun b => exists_gate_gain (hTarget b).1 (hTarget b).2 hθ
  exact ⟨h,hs⟩

/-- With one gain per user type, the benchmark depends only on the count of
projection vertices. -/
theorem benchmark_pair (h : Bool → ℚ) :
    benchmark (fun i : Users J T => h i.2) = Fintype.card (Vertex J T) *
      (Gap.gateRate (h false : ℝ) + Gap.gateRate (h true : ℝ)) := by
  unfold benchmark Users
  rw [Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_bool,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Networks.GapCore
