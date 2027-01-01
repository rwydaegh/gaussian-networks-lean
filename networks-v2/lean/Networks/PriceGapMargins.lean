import Networks.GapGateChoice
import Networks.LupinParameters
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
The scalar margins needed for the cut-set witness. At a fixed positive
signal scale, strict concavity leaves a positive margin for each of the
two slot ranks. Taking the weak links sufficiently small preserves both
margins, uniformly over all graphs of the given degree.
-/

noncomputable section

namespace Networks.PriceGap

open GapCore Lupin Filter
open scoped Topology

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]

/-- First senders see all other senders as noise. For second senders all
first inputs have already been exposed by the chain rule. -/
def CutMargins (E : EdgeSet J S) (l : Links) : Prop :=
  ∀ i : Users J S, target l i ≤
    Real.log (1 + ((channel E l).gain i i : ℝ)^2 /
      (1 + ∑ j ∈ Finset.univ.filter (fun j : Users J S =>
        j ≠ i ∧ (i.2 = false ∨ j.2 = true)), ((channel E l).gain i j : ℝ)^2)) / 2

omit [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S] in
theorem log_margin {x u : ℝ} (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) :
    x * Real.log (1 + u) < Real.log (1 + x * u) := by
  have h := strictConcaveOn_log_Ioi.2 (show 1 + u ∈ Set.Ioi (0 : ℝ) from add_pos zero_lt_one hu)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) from (zero_lt_one : (0 : ℝ) < 1))
    (by linarith only [hu]) hx (sub_pos.mpr hx')
    (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero,
    add_zero, show x * (1 + u) + (1 - x) * 1 = 1 + x * u by ring] at h
  exact h

omit [Fintype J] [DecidableEq J] [DecidableEq S] in
theorem rank_open (hS : 1 < Fintype.card S) (b : Bool) :
    0 < slotRank S b ∧ slotRank S b < 1 := by
  have hc : (1 : ℝ) < Fintype.card S := by exact_mod_cast hS
  have hp := zero_lt_one.trans hc
  have hx := div_pos zero_lt_one hp
  have hx' := (div_lt_one hp).mpr hc
  cases b
  · exact ⟨hx, hx'⟩
  · exact ⟨sub_pos.mpr hx', sub_lt_self _ hx⟩

omit [Fintype J] [DecidableEq J] [DecidableEq S] in
/-- A radius for the active SNRs and the total squared interference gain.
The radius applies to both senders, at every vertex of every graph. -/
theorem exists_margin_radius (hS : 1 < Fintype.card S) {T : ℝ} (hT : 0 < T) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ (b : Bool) (g I : ℝ), |g ^ 2 / slotRank S b - T| ≤ t →
        0 ≤ I → I ≤ ((D : ℝ) + 1) * t →
        CoreScore.isolatedRate g (slotRank S b) <
          Real.log (1 + g ^ 2 / (1 + I)) / 2 := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ b : Bool, slotRank S b * Real.log (1 + (T + t)) <
      Real.log (1 + slotRank S b * (T - t) / (1 + ((D : ℝ) + 1) * t)) := by
    refine eventually_all.mpr fun b => ?_
    obtain ⟨hx,hx'⟩ := rank_open hS b
    have hc : ContinuousAt (fun t : ℝ =>
        Real.log (1 + slotRank S b * (T - t) / (1 + ((D : ℝ) + 1) * t)) -
          slotRank S b * Real.log (1 + (T + t))) 0 := by
      fun_prop (disch := simp only [sub_zero,add_zero,mul_zero,div_one]; positivity)
    have hpos : 0 < Real.log (1 + slotRank S b * (T - 0) / (1 + ((D : ℝ) + 1) * 0)) -
          slotRank S b * Real.log (1 + (T + 0)) := by
      simpa using sub_pos.mpr (log_margin hx hx' hT)
    filter_upwards [hc.eventually (lt_mem_nhds hpos)] with t ht
    exact sub_pos.mp ht
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min δ T, lt_min hδ hT, ?_⟩
  intro t ht htδ b g I hg hI hI'
  obtain ⟨htδ, htT⟩ := lt_min_iff.mp htδ
  have hx := (rank_open hS b).1
  have hcenter := hclose (show dist t 0 < δ by simpa [Real.dist_eq, abs_of_pos ht]) b
  have hlow : slotRank S b * (T - t) ≤ g ^ 2 := by
    rw [mul_comm, ← le_div_iff₀ hx]
    linarith only [(abs_le.mp hg).1]
  have hhigh : g ^ 2 / slotRank S b ≤ T + t := by linarith only [(abs_le.mp hg).2]
  unfold CoreScore.isolatedRate
  apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add_right hhigh 1)) hx.le) ?_
  apply hcenter.trans_le
  have hm := sub_pos.mpr htT
  refine Real.log_le_log (by positivity) (add_le_add_right ?_ _)
  exact (div_le_div_of_nonneg_right hlow (by positivity)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (add_le_add_right hI' _))

end Networks.PriceGap
