import Networks.ICSumCoding
import Networks.ICSumDensity
import Networks.ICSumSequence

/-! The two constraints give the same entire operational region for unit powers.
This conclusion uses only density and outer coding, without any computability
or Gaussian converse argument. -/

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] (H : ScalarIC ι)

private theorem shrink_approx (R : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 3*δ < 1 / 2 ∧
      ∀ i, R i - ε / 2 < (1 - 2 * (3*δ)) * (R i - δ) - δ := by
  have hm : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ i, R i - ε / 2 < (1 - 2 * (3*δ)) * (R i - δ) - δ := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun δ : ℝ => (1 - 2 * (3*δ)) * (R i - δ) - δ := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).eventually
      (lt_mem_nhds (by simpa using sub_lt_self (R i) (half_pos hε)))
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), 3*δ < 1/2 :=
    ((continuous_const.mul continuous_id).continuousWithinAt (x := (0 : ℝ))).eventually
      (gt_mem_nhds (by norm_num))
  have h₀ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h₀.and (ht.and hm)).exists

theorem region_eq_averageRegion (hpow : ∀ i, H.power i = 1) : H.region = H.averageRegion := by
  refine Set.Subset.antisymm H.region_subset_averageRegion ?_
  intro R hR
  refine ⟨hR.1,fun ε hε L => ?_⟩
  obtain ⟨δ,hδ,ht,hsmall⟩ := shrink_approx R hε
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n,hn,hn',u,hp,hr,he⟩ := hR.2 δ hδ (N+1)
  have hl : 1 / (n : ℝ) ≤ δ :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ n by exact_mod_cast hn')).trans hN.le
  obtain ⟨v,_,hm,hv,he'⟩ := ICSum.density H u hn hpow hp δ hδ
  have hc := H.finite_inner hn v (t := 3 * δ) (by linarith) (fun i => by
    rw [expected_energy_eq v,hpow i,Rat.cast_one,mul_one]
    exact hv i)
  obtain ⟨d,hd,hL,w,hw,hw',he''⟩ := hc.2 _ (half_pos hε) L
  refine ⟨d,hd,hL,w,hw,fun i => ?_,he''.trans (half_le_self hε.le)⟩
  apply le_trans _ (hw' i)
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he₁ := (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans hl
  have hr₁ := mul_le_mul_of_nonneg_left (hr i) (show 0 ≤ 1 - 2 * (3*δ) by linarith)
  have hs := (hsmall i).le.trans (sub_le_sub hr₁ he₁)
  unfold User.rate at hs
  rw [← mul_div_assoc, ← sub_div, ← hm i] at hs
  exact (show R i - ε ≤ R i - ε / 2 - ε / 2 by linarith).trans
    (sub_le_sub (hs.trans (le_max_right _ _)) le_rfl)

end Networks.ScalarIC

#print axioms Networks.ScalarIC.region_eq_averageRegion
