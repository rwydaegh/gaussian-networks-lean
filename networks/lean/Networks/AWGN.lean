import Networks.AWGNRestrict
import Letters.PackingCode
import Letters.GaussianInputs
import Letters.FiniteChannel

/-!
Scalar Gaussian links. The strong law controls the noise norm. An
independent finite-alphabet approximation of a Gaussian input, followed
by private-layer packing and word repair, works at every large length.
-/
noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory Filter Letters Letters.Channel Letters.Packing
open scoped Topology

theorem noise_tail {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (stdGaussian (Space n)).real {z | ¬ ‖z‖ ≤ 2 * Real.sqrt n} ≤ ε := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have h : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
    simpa [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp h
  have hm : (∫ x, x ^ 2 ∂gaussianReal 0 1) < 4 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at h
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((PackingLLN.upper (by fun_prop) hi hm).eventually (gt_mem_nhds he))
  refine ⟨N, fun n hn => ?_⟩
  have hmap : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) =
      stdGaussian (Space n) := map_pi_eq_stdGaussian
  have hbad : MeasurableSet {z : Space n | ¬ ‖z‖ ≤ 2 * Real.sqrt n} :=
    (measurableSet_le measurable_norm measurable_const).compl
  have hmeas : Measurable (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [← hmap, map_measureReal_apply hmeas hbad]
  refine (measureReal_mono ?_).trans (le_of_lt (hN n hn))
  intro x hx
  have hg : 2 * Real.sqrt n < ‖WithLp.toLp 2 x‖ := lt_of_not_ge hx
  have hs := pow_lt_pow_left₀ hg (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hs
  change (n : ℝ) * 4 < ∑ i, x i ^ 2
  rw [mul_comm]
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using hs

private theorem finite_gaussian {P r : ℝ} (hp : 0 < P) (hr : 0 ≤ r)
    (h : r < Real.log (1 + P) / 2) :
    ∃ (s δ : ℝ) (u v : Sender 1), r < s / 2 ∧ 0 < s ∧ 0 < δ ∧
      (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < (↑(1 : ℕ) : ℝ) * P ∧
      (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < (↑(1 : ℕ) : ℝ) * P ∧
      (∀ i j, Packing.rate 1 s 0 0 i j + δ < u.output v 0 i j - v.residual 0) ∧
      (∀ i j, Packing.rate 1 s 0 0 i j + δ < v.output u 0 i j - u.residual 0) := by
  obtain ⟨q, hq, hqP⟩ := exists_between (show Real.exp (2*r) - 1 < P by
    have h' := (Real.exp_lt_exp.mpr (show 2*r < Real.log (1+P) by linarith))
    rw [Real.exp_log (by positivity)] at h'
    linarith)
  have hq0 : 0 ≤ q := by linarith [Real.one_le_exp (show 0 ≤ 2*r by positivity)]
  have hq' : 2*r < Real.log (1+q) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    linarith
  obtain ⟨s, hs, hsq⟩ := exists_between hq'
  let δ := (Real.log (1+q) - s) / 4
  let z := GaussianInputs.input 1 hq0 le_rfl
  have hz : z.power = q := GaussianInputs.power Nat.one_pos hq0 le_rfl
  have hrow (i j : Bool) : Channel.row 0 z z i j = Real.log (1+q) := by
    rw [GaussianInputs.row_eq Nat.one_pos rfl]
    simp [GaussianRows.f]
  obtain ⟨X,Y,hxy,_,_,hx,hy⟩ := finite_approximation 0 0 z z
  have elt (A B : ℕ → Input 1) (ht : ∀ i j, Tendsto (fun k => Channel.row 0 (A k) (B k) i j)
      atTop (𝓝 (Channel.row 0 z z i j))) :
      ∀ᶠ k in atTop, ∀ i j, s + 2 * δ < Channel.row 0 (A k) (B k) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => (ht i j).eventually
      (lt_mem_nhds ?_)
    rw [hrow]
    unfold δ
    linarith
  obtain ⟨k, hk, hk'⟩ := ((elt X Y hx).and (elt Y X hy)).exists
  obtain ⟨hX, hY, hpX, hpY⟩ := hxy k
  have hP := hz.trans_lt hqP
  refine ⟨s, δ, (X k).sender hX.1 hX.2, (Y k).sender hY.1 hY.2, by linarith, by linarith,
    by unfold δ; linarith, strict_power _ hX Nat.one_pos (hpX.trans_lt hP),
    strict_power _ hY Nat.one_pos (hpY.trans_lt hP), ?_, ?_⟩
  · intro i j
    rw [sender_output, sender_residual 0 (X k)]
    specialize hk i j
    unfold Channel.row at hk
    norm_num at hk
    cases i <;> cases j <;> simp [Packing.rate] at * <;> linarith
  · intro i j
    rw [sender_output, sender_residual 0 (Y k)]
    specialize hk' i j
    unfold Channel.row at hk'
    norm_num at hk'
    cases i <;> cases j <;> simp [Packing.rate] at * <;> linarith

private theorem unit_codes {P r ε : ℝ} (hp : 0 < P) (hr : 0 ≤ r)
    (h : r < Real.log (1 + P) / 2) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ u v : Operational.User n,
      u.energy P ∧ r < u.rate ∧ u.error v 0 ≤ ε := by
  obtain ⟨s, δ, u, v, hrs, hs, hd, hu, hv, h₁, h₂⟩ := finite_gaussian hp hr h
  have ht := receiverRisk_tendsto (a := 0) u v hs.le le_rfl le_rfl hd (fun i j _ => h₁ i j)
  have ht' := receiverRisk_tendsto (a := 0) v u hs.le le_rfl le_rfl hd (fun i j _ => h₂ i j)
  have ht₀ := ((ht.add ht').add (u.powerRisk_tendsto hu)).add (v.powerRisk_tendsto hv)
  have hrate := tendsto_message_rate Nat.one_pos hs.le (le_refl (0 : ℝ))
  simp only [zero_add] at ht₀
  simp only [add_zero] at hrate
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ht₀.eventually (gt_mem_nhds he)).and (hrate.eventually (lt_mem_nhds hrs)))
  refine ⟨N, fun n hn => ?_⟩
  let C := Fin (size n 1 0)
  let A := Fin (size n 1 s)
  let : Nonempty C := size_nonempty n 1 le_rfl
  let : Nonempty A := size_nonempty n 1 hs.le
  have hb (i j : Bool) (_ : 0 < count C A C i j) : 0 < Packing.rate 1 s 0 0 i j := by
    cases i <;> cases j <;> simp [Packing.rate, hs]
  obtain ⟨U, V, hU, _, hrU, _, heU⟩ :=
    u.extract_code v (m := n) (C := C) (P := A) (D := C) (R := A) (a := 0) (b := 0)
      (ε := receiverRisk u v 0 s 0 0 δ n) (η := receiverRisk v u 0 s 0 0 δ n)
      hp.le hp.le (decoder u v 0 (Packing.rate 1 s 0 0) δ n)
      (decoder v u 0 (Packing.rate 1 s 0 0) δ n)
      (measurable_decoder_fixed u v 0 (Packing.rate 1 s 0 0) δ n)
      (measurable_decoder_fixed v u 0 (Packing.rate 1 s 0 0) δ n)
      (fun i j => decoder_error u v 0 (Packing.rate 1 s 0 0) δ n i j hb)
      (fun i j => decoder_error v u 0 (Packing.rate 1 s 0 0) δ n i j hb)
  have hresult : ∃ u v : Operational.User (n * 1),
      u.energy P ∧ r < u.rate ∧ u.error v 0 ≤ ε := by
    refine ⟨U, V, hU, hrU.symm ▸ (hN n hn).2, ?_⟩
    exact (Operational.first_le_error U V 0 0).trans (heU.trans (le_of_lt (hN n hn).1))
  exact Eq.mp (congrArg (fun l : ℕ => ∃ u v : Operational.User l,
    u.energy P ∧ r < u.rate ∧ u.error v 0 ≤ ε) (Nat.mul_one n)) hresult

/-- Uniform in the length above a threshold and in the distribution of
a finite payload obtained from the uniform source index. The selected
encoder satisfies the word bound for every payload index. -/
theorem awgn_books {p g r ε : ℝ} (hp : 0 < p) (hr : r < Real.log (1 + g^2 * p)/2)
    (he : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    ∀ {M A : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
      [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] (a : M → A),
    Real.log (Fintype.card A : ℝ) / n ≤ r →
    ∃ (x : A → Space n) (d : Space n → A), (∀ i, ‖x i‖ ^2 ≤ n*p) ∧ Measurable d ∧
      ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
        {w | d (g • x (a w.1) + w.2) ≠ a w.1} ≤ ε := by
  by_cases hr0 : 0 ≤ r
  · have hg : g ≠ 0 := by
      intro hg
      simp [hg] at hr
      linarith
    have hP : 0 < g ^ 2 * p := by positivity
    obtain ⟨N, hN⟩ := unit_codes hP hr0 hr he
    refine ⟨N, ?_⟩
    intro n hn hNn M A _ _ _ _ _ _ _ _ a ha
    obtain ⟨u, v, hu, hru, heu⟩ := hN n hNn
    have hc : Fintype.card A ≤ Fintype.card u.M := by
      by_contra! hlt
      have h₀ : (0 : ℝ) < Fintype.card u.M := by exact_mod_cast Fintype.card_pos
      have hlog := Real.log_lt_log h₀ (show (Fintype.card u.M : ℝ) < Fintype.card A by
        exact_mod_cast hlt)
      exact (ha.trans_lt hru).not_ge (div_le_div_of_nonneg_right hlog.le (Nat.cast_nonneg _))
    obtain ⟨x, d, hx, hd, he'⟩ := awgn_restrict u v hu heu a hc
    refine ⟨fun i => g⁻¹ • x i, d, ?_, hd, ?_⟩
    · intro i
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_le_iff₀ (by positivity)]
      exact (hx i).trans_eq (by ring)
    · simpa only [smul_inv_smul₀ hg] using he'
  · refine ⟨0, ?_⟩
    intro n hn hNn M A _ _ _ _ _ _ _ _ a ha
    exact (hr0 ((div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A)))
      (Nat.cast_nonneg _)).trans ha)).elim

end Networks.Parity
