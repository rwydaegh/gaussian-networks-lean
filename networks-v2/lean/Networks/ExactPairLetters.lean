import Networks.ExactBase
import Letters.CenterChannel
import Letters.FiniteChannel
import Letters.GaussianInputs
import Letters.SenderChannel

/-! Finite input laws for the two successive decoding steps on the
coherent relay link. Independent centered letters retain the power
backoff when the first transmitter adds its two layers. -/

noncomputable section

namespace Networks.Exact

open MeasureTheory Filter Letters Letters.Channel
open scoped Topology RealInnerProductSpace

private theorem sender_integral (x : Input 1) (hx : x.FiniteAlphabet) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : Space 1 → E),
      let a := x.sender hx.1 hx.2
      (∫ i, g (a.X i.2) ∂a.joint.dist) = ∫ w, g (x.X w) ∂x.μ := by
  intro E _ _ _ g
  let a := x.sender hx.1 hx.2
  change (∫ i, g (a.X i.2) ∂a.joint.dist) = _
  have hg : Integrable (fun i : a.W × a.I => g (a.X i.2)) a.joint.dist :=
    Integrable.of_finite
  rw [sender_joint_dist] at hg ⊢
  exact integral_map
    (x.measurable_label.rangeFactorization.prodMk x.measurable_X.rangeFactorization).aemeasurable
    hg.aestronglyMeasurable

private theorem scaled_energy (a : Sender 1) (k : ℝ) :
    (∫ i, ‖k • a.X i.2‖ ^ 2 ∂a.joint.dist) =
      k ^ 2 * ∫ i, ‖a.X i.2‖ ^ 2 ∂a.joint.dist := by
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact integral_const_mul _ _

private theorem pair_energy (a b : Sender 1) (α β : ℝ)
    (ha : (∫ i, a.X i.2 ∂a.joint.dist) = 0) :
    (∫ i, ‖α • a.X i.1.2 + β • b.X i.2.2‖ ^ 2 ∂a.joint.dist.prod b.joint.dist) =
      α ^ 2 * (∫ i, ‖a.X i.2‖ ^ 2 ∂a.joint.dist) +
      β ^ 2 * (∫ i, ‖b.X i.2‖ ^ 2 ∂b.joint.dist) := by
  let X := fun i : a.W × a.I => α • a.X i.2
  let Y := fun i : b.W × b.I => β • b.X i.2
  have hX : Integrable X a.joint.dist := Integrable.of_finite
  have hY : Integrable Y b.joint.dist := Integrable.of_finite
  have hc : (∫ i, ⟪X i.1, Y i.2⟫ ∂a.joint.dist.prod b.joint.dist) = 0 := by
    rw [show (∫ i, ⟪X i.1, Y i.2⟫ ∂a.joint.dist.prod b.joint.dist) =
      ⟪∫ i, X i ∂a.joint.dist, ∫ i, Y i ∂b.joint.dist⟫ from
      integral_prod_bilin (innerSL ℝ) hX hY]
    simp [X, integral_smul, ha]
  change (∫ i, ‖X i.1 + Y i.2‖ ^ 2 ∂a.joint.dist.prod b.joint.dist) = _
  simp_rw [norm_add_sq_real]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hc,
    integral_fun_fst (fun i => ‖X i‖ ^ 2), integral_fun_snd (fun i => ‖Y i‖ ^ 2),
    probReal_univ, probReal_univ,
    one_smul, one_smul, mul_zero, add_zero]
  exact congrArg₂ (· + ·) (scaled_energy a α) (scaled_energy b β)

private theorem sender_margin (x y : Input 1) (hx : x.FiniteAlphabet) (hy : y.FiniteAlphabet)
    {c h : ℝ} (i k : Bool) (hr : 2 * h < Channel.row c x y i k) :
    h < (x.sender hx.1 hx.2).output (y.sender hy.1 hy.2) c i k -
      (y.sender hy.1 hy.2).residual c := by
  rw [sender_output, sender_residual c x y]
  unfold Channel.row at hr
  norm_num at hr
  linarith

/-- After scaling both Gaussian layer powers down by the same factor,
finite centered alphabets approach both decoding margins while using
strictly less than unit power at either transmitter. -/
theorem exact_pair_letters {l u p rA rB : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hp : 0 < p) (hp1 : p < 1) (hA : rA < j l p) (hB : rB < f l u p - j l p) :
    ∃ (a b : Letters.Sender 1) (s t d α β γ : ℝ),
      rA < s ∧ rB < t ∧ 0 < s ∧ 0 < t ∧ 0 < d ∧
      l * α = 1 ∧ l * β + u * γ = 1 ∧
      (∀ i k : Bool, s + d < a.output b 0 i k - b.residual 0) ∧
      (∀ i k : Bool, t + d < b.output a 1 i k - a.residual 1) ∧
      (∫ i, ‖α • a.X i.1.2 + β • b.X i.2.2‖ ^ 2 ∂a.joint.dist.prod b.joint.dist) < 1 ∧
      (∫ i, ‖γ • b.X i.2‖ ^ 2 ∂b.joint.dist) < 1 := by
  have hsplit : 0 < 1 - p := sub_pos.mpr hp1
  let c := l * Real.sqrt (1 - p) + u
  have hc : 0 < c := by dsimp [c]; positivity
  let v := l ^ 2 * p
  let w := c ^ 2
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  let J := fun k : ℝ => Real.log (1 + k * v) / 2
  let Q := fun k : ℝ => (Real.log (1 + k * w + k * v) - Real.log (1 + k * v)) / 2
  have hj : J 1 = j l p := by simp [J, j, v]
  have hq : Q 1 = f l u p - j l p := by
    have htotal : 1 + w + v = 1 + l ^ 2 + u ^ 2 + 2 * l * u * Real.sqrt (1 - p) := by
      dsimp [w, v, c]
      rw [add_sq, mul_pow, Real.sq_sqrt hsplit.le]
      ring
    simp only [Q, one_mul, htotal, f, j, v, sub_div]
  have hJpos : 0 < J 1 := by
    simpa [J] using div_pos (Real.log_pos (by linarith : 1 < 1 + v)) (by norm_num : 0 < (2 : ℝ))
  have hQpos : 0 < Q 1 := by
    simp only [Q, one_mul]
    exact div_pos (sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))) (by norm_num)
  have hJ : ContinuousAt J 1 := by
    exact ((show ContinuousAt (fun k : ℝ => 1 + k * v) 1 by fun_prop).log
      (by dsimp; positivity)).div_const 2
  have hQ : ContinuousAt Q 1 := by
    exact (((show ContinuousAt (fun k : ℝ => 1 + k * w + k * v) 1 by fun_prop).log
      (by dsimp; positivity)).sub
      ((show ContinuousAt (fun k : ℝ => 1 + k * v) 1 by fun_prop).log
        (by dsimp; positivity))).div_const 2
  have hJA : max rA 0 < J 1 := max_lt (hj.symm ▸ hA) hJpos
  have hQB : max rB 0 < Q 1 := max_lt (hq.symm ▸ hB) hQpos
  have hkpos : ∀ᶠ k in 𝓝 (1 : ℝ), 0 < k := lt_mem_nhds zero_lt_one
  have hgood : ∀ᶠ k in 𝓝[<] (1 : ℝ),
      (0 < k ∧ max rA 0 < J k ∧ max rB 0 < Q k) ∧ k < 1 :=
    ((hkpos.filter_mono nhdsWithin_le_nhds).and
      (((hJ.eventually (lt_mem_nhds hJA)).filter_mono nhdsWithin_le_nhds).and
        ((hQ.eventually (lt_mem_nhds hQB)).filter_mono nhdsWithin_le_nhds))).and
      eventually_mem_nhdsWithin
  obtain ⟨k, ⟨hk, hJs, hQt⟩, hk1⟩ := hgood.exists
  obtain ⟨s, hs, hsJ⟩ := exists_between hJs
  obtain ⟨t, ht, htQ⟩ := exists_between hQt
  let d := min (J k - s) (Q k - t) / 2
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr hsJ) (sub_pos.mpr htQ)) (by norm_num)
  have hsd : s + d < J k := by
    have h := min_le_left (J k - s) (Q k - t)
    change 0 < min (J k - s) (Q k - t) / 2 at hd
    dsimp [d]
    linarith
  have htd : t + d < Q k := by
    have h := min_le_right (J k - s) (Q k - t)
    change 0 < min (J k - s) (Q k - t) / 2 at hd
    dsimp [d]
    linarith
  let x := GaussianInputs.input 1 (mul_nonneg hk.le hv.le) le_rfl
  let y := GaussianInputs.input 1 (mul_nonneg hk.le hw.le) le_rfl
  have hx : x.power = k * v := GaussianInputs.power Nat.one_pos _ _
  have hy : y.power = k * w := GaussianInputs.power Nat.one_pos _ _
  have hrowA (i m : Bool) : Channel.row 0 x y i m = 2 * J k := by
    rw [GaussianInputs.row_eq Nat.one_pos (show (0 : ℝ) ^ 2 = 0 by norm_num)]
    simp [GaussianRows.f, J]
    ring
  have hrowB (i m : Bool) : Channel.row 1 y x i m = 2 * Q k := by
    rw [GaussianInputs.row_eq Nat.one_pos (show (1 : ℝ) ^ 2 = 1 by norm_num)]
    simp [GaussianRows.f, Q]
    ring
  obtain ⟨X, Y, hXY, _, _, hXA, hYB⟩ := finite_approximation 0 1 x y
  have hX' : ∀ᶠ n in atTop, ∀ i m, 2 * (s + d) < Channel.row 0 (X n) (Y n) i m :=
    eventually_all.mpr fun i => eventually_all.mpr fun m =>
      (hXA i m).eventually (lt_mem_nhds (by rw [hrowA]; linarith))
  have hY' : ∀ᶠ n in atTop, ∀ i m, 2 * (t + d) < Channel.row 1 (Y n) (X n) i m :=
    eventually_all.mpr fun i => eventually_all.mpr fun m =>
      (hYB i m).eventually (lt_mem_nhds (by rw [hrowB]; linarith))
  obtain ⟨n, hnA, hnB⟩ := (hX'.and hY').exists
  obtain ⟨ha', hb', hpA, hpB⟩ := hXY n
  let A := (X n).centered
  let B := (Y n).centered
  have ha : A.FiniteAlphabet := ⟨(X n).centered_finite ha'.1, (X n).centered_label_finite ha'.2⟩
  have hb : B.FiniteAlphabet := ⟨(Y n).centered_finite hb'.1, (Y n).centered_label_finite hb'.2⟩
  let a := A.sender ha.1 ha.2
  let b := B.sender hb.1 hb.2
  have hma : (∫ i, a.X i.2 ∂a.joint.dist) = 0 :=
    (sender_integral A ha id).trans (X n).centered_mean
  have hpa : (∫ i, ‖a.X i.2‖ ^ 2 ∂a.joint.dist) ≤ k * v := by
    rw [sender_integral A ha (fun z => ‖z‖ ^ 2)]
    have h := ((X n).centered_power_le.trans hpA).trans_eq hx
    simpa only [A, Input.power, Nat.cast_one, div_one] using h
  have hpb : (∫ i, ‖b.X i.2‖ ^ 2 ∂b.joint.dist) ≤ k * w := by
    rw [sender_integral B hb (fun z => ‖z‖ ^ 2)]
    have h := ((Y n).centered_power_le.trans hpB).trans_eq hy
    simpa only [B, Input.power, Nat.cast_one, div_one] using h
  refine ⟨a, b, s, t, d, l⁻¹, Real.sqrt (1-p) / c, c⁻¹, (le_max_left _ _).trans_lt hs,
    (le_max_left _ _).trans_lt ht, (le_max_right _ _).trans_lt hs,
    (le_max_right _ _).trans_lt ht, hd, mul_inv_cancel₀ hl.ne', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, ← div_eq_mul_inv, ← add_div]
    exact div_self hc.ne'
  · intro i m
    apply sender_margin A B ha hb i m
    rw [row_centered]
    exact hnA i m
  · intro i m
    apply sender_margin B A hb ha i m
    rw [row_centered]
    exact hnB i m
  · rw [pair_energy a b _ _ hma]
    refine (add_le_add (mul_le_mul_of_nonneg_left hpa (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hpb (sq_nonneg _))).trans_lt ?_
    have hleft : (l⁻¹) ^ 2 * (k * v) = k * p := by
      dsimp [v]
      field_simp
    have hright : (Real.sqrt (1 - p) / c) ^ 2 * (k * w) = k * (1 - p) := by
      rw [div_pow, Real.sq_sqrt hsplit.le]
      dsimp [w]
      field_simp
    rw [hleft, hright]
    linarith only [hk1]
  · rw [scaled_energy]
    refine (mul_le_mul_of_nonneg_left hpb (sq_nonneg _)).trans_lt ?_
    have hright : (c⁻¹) ^ 2 * (k * w) = k := by
      dsimp [w]
      field_simp
    rwa [hright]

end Networks.Exact
