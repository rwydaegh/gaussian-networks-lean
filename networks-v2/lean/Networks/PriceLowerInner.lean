import Networks.PriceLowerBase
import Networks.AWGN

/-!
Choose one scalar inner code before knowing the dimension of the graph
witness. A strict power margin and two bits per inner word absorb the rank
perturbation, the Hamming ball volume and the outer code expurgation.
-/

noncomputable section

namespace Networks.Price

open Filter Letters Letters.Operational CoreScore
open scoped Topology

private theorem inner_parameters {g x ε : ℝ} (hg : 0 < g) (hx : 0 < x) (hε : 0 < ε) :
    ∃ t P s δ : ℝ, 0 < t ∧ 0 < 1 - 2 * t ∧ 0 < P ∧ 0 < s ∧
      s < Real.log (1 + g ^ 2 * P) / 2 ∧ 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → x / 2 ≤ y ∧ y * P ≤ 1 ∧
        isolatedRate g x - ε ≤ y * ((1 - 2 * t) * s - t) := by
  let P (t : ℝ) := 1 / x - t
  let s (t : ℝ) := Real.log (1 + g ^ 2 * P t) / 2 - t
  have hp0 : 0 < P 0 := by simpa [P] using one_div_pos.mpr hx
  have hs0 : 0 < s 0 := by
    simpa [s] using half_pos (Real.log_pos
      (show 1 < 1 + g ^ 2 * P 0 from lt_add_of_pos_right _ (by positivity)))
  have hp : ContinuousAt P 0 := by unfold P; fun_prop
  have hs : ContinuousAt s 0 := by unfold s; fun_prop (disch := positivity)
  have hc : ContinuousAt (fun t => x * ((1 - 2 * t) * s t - t)) 0 := by fun_prop
  have h0 : isolatedRate g x - ε < x * ((1 - 2 * 0) * s 0 - 0) := by
    have he : x * ((1 - 2 * 0) * s 0 - 0) = isolatedRate g x := by
      simp only [s, P, sub_zero, mul_zero, one_mul, isolatedRate, mul_one_div]
      ring
    exact (sub_lt_self _ hε).trans_eq he.symm
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 2 ∧ 0 < P t ∧ 0 < s t ∧
      isolatedRate g x - ε < x * ((1 - 2 * t) * s t - t) :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)).and
      ((hp.eventually (lt_mem_nhds hp0)).and
        ((hs.eventually (lt_mem_nhds hs0)).and (hc.eventually (lt_mem_nhds h0))))
  obtain ⟨t, ht, ht', hpt, hst, hct⟩ :=
    (eventually_mem_nhdsWithin.and (hgood.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  change 0 < t at ht
  have hxp : x * P t < 1 := by
    rw [show x * P t = 1 - x * t by
      unfold P; field_simp]
    exact sub_lt_self _ (mul_pos hx ht)
  have hy : ∀ᶠ y : ℝ in 𝓝 x, x / 2 < y ∧ y * P t < 1 ∧
      isolatedRate g x - ε < y * ((1 - 2 * t) * s t - t) :=
    (lt_mem_nhds (half_lt_self hx)).and
      (((continuousAt_id.mul_const _).eventually (gt_mem_nhds hxp)).and
        ((continuousAt_id.mul_const _).eventually (lt_mem_nhds hct)))
  obtain ⟨δ, hδ, hdist⟩ := Metric.eventually_nhds_iff.mp hy
  refine ⟨t, P t, s t, δ, ht, by linarith, hpt, hst, sub_lt_self _ ht, hδ, ?_⟩
  intro y h
  obtain ⟨h₁,h₂,h₃⟩ := hdist (show dist y x < δ by rwa [Real.dist_eq])
  exact ⟨h₁.le,h₂.le,h₃.le⟩

private theorem inner_awgn {p g s ε : ℝ} (hp : 0 < p) (hs : 0 ≤ s)
    (hcap : s < Real.log (1 + g^2 * p) / 2) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∃ u : User B,
      u.energy p ∧ s ≤ u.rate ∧ isolatedError g u ≤ ε := by
  obtain ⟨q, hsq, hq⟩ := exists_between hcap
  have hq0 : 0 ≤ 2*q := mul_nonneg (by norm_num) (hs.trans hsq.le)
  obtain ⟨N, hN⟩ := Parity.awgn_books hp hq he
  have ht := Packing.tendsto_size_rate Nat.one_pos hq0
  simp only [Nat.mul_one, mul_div_cancel_left₀ q (by norm_num : (2 : ℝ) ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N, ht.eventually (lt_mem_nhds hsq)]
    with B hB hBN hr
  let A := Fin (Packing.size B 1 (2 * q))
  let : Nonempty A := Packing.size_nonempty B 1 hq0
  have hcard : Real.log (Fintype.card A) / B ≤ q := by
    simpa only [A, Fintype.card_fin, Nat.mul_one,
      mul_div_cancel_left₀ q (by norm_num : (2 : ℝ) ≠ 0)] using
        (Packing.normalized_bounds hB Nat.one_pos hq0).2
  obtain ⟨X, D, hx, hd, he'⟩ := hN B hB hBN (id : A → A) hcard
  let u : User B := { M := A, X := X, decode := D, measurable_decode := hd }
  refine ⟨u, hx, ?_, he'⟩
  change s ≤ Real.log (Fintype.card A) / B
  rw [Fintype.card_fin]
  exact le_of_lt hr

/-- All sufficiently long inner lengths work. At each length the same
code works for all nearby rank fractions and all ambient dimensions. -/
theorem robust_inner {g x ε : ℝ} (hg : 0 < g) (hx : 0 < x) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∃ t P δ : ℝ, 0 < t ∧ 0 < δ ∧ ∃ u : User B,
      u.energy P ∧ isolatedError g u ≤ t * ε / 8 ∧
      ∀ d r : ℕ, 0 < d → |(r : ℝ) / d - x| < δ → 0 < r ∧ x / 2 ≤ (r : ℝ) / d ∧
        (r : ℝ) * ((B : ℝ) * P) ≤ (d * B : ℕ) ∧
        isolatedRate g x - ε ≤
          ((r : ℝ) * ((1 - 2 * t) * Real.log (Fintype.card u.M) - Real.log 2) - Real.log 2) /
            (d * B : ℕ) := by
  obtain ⟨t,P,s,δ,ht,ht',hP,hs,hcap,hδ,hr⟩ := inner_parameters hg hx hε
  have hB : ∀ᶠ B : ℕ in atTop, 2 * Real.log 2 / t < (B : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop 0, hB,
    inner_awgn hP hs.le hcap (show 0 < t * ε / 8 by positivity)] with B hB hsize huser
  obtain ⟨u,hu,hrate,herr⟩ := huser
  refine ⟨t,P,δ,ht,hδ,u,hu,herr,?_⟩
  intro d r hd hclose
  obtain ⟨hfrac,hpow,hcost⟩ := hr _ hclose
  have hpos : 0 < r := by
    by_contra! h
    have hh := (half_pos hx).trans_le hfrac
    simp [Nat.eq_zero_of_le_zero h] at hh
  have hd' : 0 < (d : ℝ) := by positivity
  have hB' : 0 < (B : ℝ) := by positivity
  refine ⟨hpos,hfrac,?_,hcost.trans ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd', one_mul] at hpow
    rw [Nat.cast_mul, mul_comm (B : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow hB'.le
  · have hsB := (le_div_iff₀ hB').mp hrate
    have hlog : Real.log 2 ≤ (r : ℝ) * Real.log 2 :=
      le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast hpos)
    have hsize' := (div_lt_iff₀ ht).mp hsize
    have hk := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsB ht'.le) (Nat.cast_nonneg r)
    have hc := mul_le_mul_of_nonneg_left hsize'.le (Nat.cast_nonneg r)
    rw [Nat.cast_mul, le_div_iff₀ (mul_pos hd' hB')]
    rw [show (r : ℝ) / d * ((1 - 2 * t) * s - t) * (d * B) =
        r * ((1 - 2 * t) * s - t) * B by field_simp]
    linarith only [hk,hc,hlog]

end Networks.Price
