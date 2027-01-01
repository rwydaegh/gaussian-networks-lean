import Networks.ICSumBound
import Networks.ICSumDensity
import Networks.ICSumCoding
import Networks.ICSumCertificate
import Networks.EnumSearch

/-! Hamming coding and a countable family of cofinal lower bounds. -/
noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {H : ScalarIC ι} {α : Type} [Primcodable α]

namespace Certificate

variable (b : Certificate H α)

def rate (a : α) : ℝ := Enum.certSumRate (Fintype.card ι) (b.m a) (b.n a) (b.t a).val

theorem rate_eq {a : α} {n : ℕ} (u : ι → User n)
    (hm : b.m a = ∏ i, Fintype.card (u i).M) (hn : b.n a + 1 = n) :
    b.rate a = ∑ i,
      ((1 - 2*((b.t a).val : ℝ)) * Real.log (Fintype.card (u i).M) - Real.log 2) / n := by
  have hm' (i : ι) (_ : i ∈ Finset.univ) : (Fintype.card (u i).M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn' : (b.n a : ℝ) + 1 = n := by exact_mod_cast hn
  rw [rate, Enum.certSumRate, hm, hn', Nat.cast_prod, Real.log_prod hm', Finset.mul_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- Every certificate is a lower bound for the operational peak sum. -/
theorem sound_bound (hpow : ∀ i, H.power i = 1)
    (a : α) (ha : b.valid a = true) : b.rate a ≤ H.sumCapacity := by
  obtain ⟨d,u,hm,hn,_,_,he,hp⟩ := b.sound a ha
  have hd : 0 < d := by omega
  have hr := H.finite_inner hd u he (fun i => by
    rw [ScalarIC.expected_energy_eq u, hpow i, Rat.cast_one, mul_one]
    exact hp i)
  rw [b.rate_eq u hm hn]
  exact (Finset.sum_le_sum (fun i _ => le_max_right _ _)).trans
    (le_csSup (ScalarIC.DirectBound.peak_bdd H.directBound) (Set.mem_image_of_mem _ hr))

private theorem exists_margin (R : ι → ℝ) {y : ℝ} (hy : y < ∑ i, R i) :
    ∃ ε : ℝ, 0 < ε ∧ (2 * (Fintype.card ι : ℝ) + 1) * ε < 1 / 2 ∧
      y < ∑ i, ((1 - 2 * ((2 * (Fintype.card ι : ℝ) + 1) * ε)) * (R i - ε) - ε) := by
  let T (ε : ℝ) := (2 * (Fintype.card ι : ℝ) + 1) * ε
  let f (ε : ℝ) := ∑ i, ((1 - 2 * T ε) * (R i - ε) - ε)
  have hc : Continuous f := by unfold f T; fun_prop
  have ht : Continuous T := by unfold T; fun_prop
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), T ε < 1 / 2 :=
    (ht.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by norm_num [T]))
  have h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), y < f ε :=
    (hc.continuousWithinAt (x := 0)).eventually (lt_mem_nhds (by simpa [f,T] using hy))
  have h₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (h₀.and (h₁.and h₂)).exists

private theorem component {n : ℕ} (u : User n) {t T ε r : ℝ}
    (ht : t ≤ T) (hT : T < 1 / 2) (hr : r - ε ≤ u.rate) (hn : 1 / (n : ℝ) ≤ ε) :
    (1 - 2*T) * (r - ε) - ε ≤
      ((1 - 2*t) * Real.log (Fintype.card u.M) - Real.log 2) / n := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he := (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans hn
  have hr' := (mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 - 2*T by linarith)).trans
    (mul_le_mul_of_nonneg_right (show 1 - 2*T ≤ 1 - 2*t by linarith) u.rate_nonneg)
  rw [sub_div, mul_div_assoc]
  exact sub_le_sub hr' he

/-- The finite certificates approximate any mean-power rate vector from below.
The code chosen for the vector may have arbitrarily large message alphabets. -/
theorem approx_vector (hpow : ∀ i, H.power i = 1)
    {R : ι → ℝ} (hR : R ∈ H.averageRegion) {y : ℝ} (hy : y < ∑ i, R i) :
    ∃ a : α, b.valid a = true ∧ y < b.rate a := by
  obtain ⟨ε,hε,hT,hy'⟩ := exists_margin R hy
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨d,hpos,hNd,u,hp,hr,he⟩ := hR.2 ε hε (N + 1)
  have hl : 1 / (d : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ d by exact_mod_cast hNd)).trans hN.le
  obtain ⟨v,hv,hm,hp',he'⟩ := density H u hpos hpow hp ε hε
  let T := (2 * (Fintype.card ι : ℝ) + 1) * ε
  have hsmall : (Fintype.card ι : ℝ) * H.jointError v < T := by
    have h := mul_le_mul_of_nonneg_left (he'.trans (add_le_add_left he ε))
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    unfold T
    linarith
  obtain ⟨a,ha,hm',hn,ht⟩ := b.dense d hpos v hv hp' T (by unfold T; positivity) hT hsmall
  have hm'' : b.m a = ∏ i, Fintype.card (u i).M := by simp only [hm', hm]
  refine ⟨a,ha,hy'.trans_le ?_⟩
  rw [b.rate_eq u hm'' hn]
  exact Finset.sum_le_sum fun i _ => component (u i) ht hT (hr i) hl

theorem cofinal (hpow : ∀ i, H.power i = 1)
    {y : ℝ} (hy : y < H.averageSumCapacity) :
    ∃ a : α, b.valid a = true ∧ y < b.rate a := by
  by_contra h
  apply hy.not_ge
  refine csSup_le (Set.Nonempty.image _ ⟨_,H.region_subset_averageRegion H.zero_mem⟩) ?_
  rintro _ ⟨R,hR,rfl⟩
  exact le_of_not_gt (fun hlt => h (b.approx_vector hpow hR hlt))

include b in
theorem capacities (hpow : ∀ i, H.power i = 1) : H.sumCapacity = H.averageSumCapacity := by
  refine le_antisymm (ScalarIC.DirectBound.peak_le_average H.directBound) (le_of_not_gt ?_)
  intro hlt
  obtain ⟨a,ha,he⟩ := b.cofinal hpow hlt
  exact he.not_ge (b.sound_bound hpow a ha)

end Certificate
end Networks.ICSum
