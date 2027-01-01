import Networks.HeatDensityOutput
import Networks.HeatDensityWhite
import Networks.HeatSplitCov

/-! The interference-only entropy bound. The weak observation is first
standardized to unit noise. Its covariance correction has favorable sign
after the spectral cap. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Matrix Letters.Channel MeasureTheory LupinDiscrete CoreScore.LupinNormalization

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

theorem h0_white_scale {p : Ω → ℝ} (hp : p ∈ Posterior.simplex Ω)
    (X : Ω → Space n) {a : ℝ} (ha : 0 < a) :
    h0 (mixtureDensity p (fun ω => a • X ω) (a ^ 2 • 1)) =
      (n : ℝ) * Real.log (a ^ 2) + h0 (mixtureDensity p X 1) := by
  let μ := law p
  let : IsProbabilityMeasure μ := law_probability hp
  have hm : Measurable X := measurable_of_finite _
  have hi : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    rw [← Measure.sum_smul_dirac μ]
    exact integrable_sum_dirac (fun _ => measure_ne_top _ _) (hasSum_fintype _).summable
  have hs := noiseEntropy_scale μ ha hm hi
  have ho := noiseEntropy_scale μ zero_lt_one hm hi
  simp only [one_smul, one_pow, Real.log_one, zero_add] at ho
  have hn := h0_mixtureDensity_white X zero_lt_one hp.1 hp.2
  simp only [one_smul, one_pow] at hn
  rw [h0_mixtureDensity_white _ ha hp.1 hp.2, hn, hs, ho, Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem h0_weak_noise_lower {p : Ω → ℝ} (hp : p ∈ Posterior.simplex Ω)
    (L : Ω → Space n) (hL : mean p L = 0)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosSemidef)
    (hcap : (covariance p L - Z).PosSemidef) :
    let s := t / r
    Real.log (r • 1 + t • Z).det -
      2 * densityKL (mixtureDensity p (fun ω => Real.sqrt s • L ω) 1)
        (gaussianDensity (1 + s • Z)) ≤
      h0 (mixtureDensity p (fun ω => Real.sqrt t • L ω) (r • 1)) := by
  intro s
  let X := fun ω => Real.sqrt s • L ω
  let R := 1 + s • Z
  have hs : 0 < s := div_pos ht hr
  have hR : R.PosDef := PosDef.one.add_posSemidef (hZ.smul hs.le)
  have hc : mean p X = 0 := by rw [show X = _ from rfl, mean_smul, hL, smul_zero]
  have hcov : covariance p X = s • covariance p L := by
    unfold X
    rw [covariance_smul, Real.sq_sqrt hs.le]
  have htrace : 0 ≤ (R⁻¹ * (covariance p X + 1 - R)).trace := by
    apply trace_product_nonneg hR.inv.posSemidef
    rw [hcov, show s • covariance p L + 1 - R = s • (covariance p L - Z) by
      unfold R; rw [smul_sub]; abel]
    exact hcap.smul hs.le
  have hRef := heat_reference X PosDef.one hR hp.1 hp.2 hc
  have hm : r * s = t := mul_div_cancel₀ _ hr.ne'
  have hmat : r • 1 + t • Z = r • R := by
    rw [show r • R = r • (1 + s • Z) from rfl, smul_add, smul_smul, hm]
  have hdet : Real.log (r • 1 + t • Z).det = (n : ℝ) * Real.log r + Real.log R.det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Real.log_mul (pow_pos hr n).ne' hR.det_pos.ne',
      Real.log_pow]
  have hX : (fun ω => Real.sqrt r • X ω) = (fun ω => Real.sqrt t • L ω) := by
    funext ω
    rw [show X ω = Real.sqrt s • L ω from rfl, smul_smul, ← Real.sqrt_mul hr.le, hm]
  have hw := h0_white_scale hp X (Real.sqrt_pos.mpr hr)
  rw [hX, Real.sq_sqrt hr.le] at hw
  rw [hw, hdet]
  change _ - 2 * densityKL (mixtureDensity p X 1) (gaussianDensity R) ≤ _
  linarith only [hRef, htrace]

namespace Experiment

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

theorem w_nonneg (i : V) : 0 ≤ X.w i :=
  spectralExcess_nonneg _ _

theorem baseline_nonneg (i : V) : 0 ≤ X.d i + physicalT l * X.e i + X.w i :=
  add_nonneg (add_nonneg (X.d_nonneg i) (mul_nonneg X.reg.links.t_pos.le (X.e_nonneg i)))
    (X.w_nonneg i)

theorem B₀_nonneg (i : V) : 0 ≤ X.B₀ i :=
  Finset.sum_nonneg fun j _ => X.baseline_nonneg j

theorem w_le_B₀ (i : V) : X.w i ≤ X.B₀ i := by
  have hw : X.w i ≤ X.d i + physicalT l * X.e i + X.w i :=
    le_add_of_nonneg_left (add_nonneg (X.d_nonneg i) (mul_nonneg X.reg.links.t_pos.le (X.e_nonneg i)))
  exact hw.trans (Finset.single_le_sum (f := fun j => X.d j + physicalT l * X.e j + X.w j)
    (fun j _ => X.baseline_nonneg j) (Finset.mem_insert_self i (incoming X.E i)))

theorem B₀_le_F (i : V) : X.B₀ i ≤ X.F i := by
  have hp : (1 - X.P i).PosSemidef := by
    obtain ⟨htr,hid⟩ := thresholdAt_projector T (X.hC i)
    have h : (1 - X.P i)ᴴ * (1 - X.P i) = 1 - X.P i := by
      rw [P, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, htr,
        sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hid, sub_self, sub_zero]
    rw [← h]
    exact posSemidef_conjTranspose_mul_self _
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos X.reg.links.t_pos X.reg.contact).le
    (add_nonneg (trace_product_nonneg hp (X.hC i))
      (trace_product_nonneg (thresholdAt_psd T (X.hC i)) (X.hH i))))

theorem F_nonneg (i : V) : 0 ≤ X.F i := (X.B₀_nonneg i).trans (X.B₀_le_F i)

theorem F_le_Fstar (i : V) : X.F i ≤ X.Fstar i :=
  le_add_of_nonneg_right (div_nonneg (X.D_nonneg i) (sq_nonneg _))

theorem Fstar_nonneg (i : V) : 0 ≤ X.Fstar i := (X.F_nonneg i).trans (X.F_le_Fstar i)

private theorem scaled_faint_budget {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 2 * physicalT l) (i : V) :
    s * (∑ j ∈ neighborhood X.E i,
      (X.d j + X.w j + (s + physicalXi l) * X.e j)) + X.D i ≤
      4 * ((physicalT l + physicalXi l) * X.B₀ i + X.D i) := by
  let t := physicalT l
  let ξ := physicalXi l
  have ht : 0 ≤ t := X.reg.links.t_pos.le
  have hξ : 0 ≤ ξ := X.reg.links.xi_pos.le
  have hse : s * (s + ξ) ≤ 4 * (t + ξ) * t := by
    have hu := mul_le_mul hs' (add_le_add_left hs' ξ) (add_nonneg hs hξ) (by positivity)
    change s * (s + ξ) ≤ 2 * t * (2 * t + ξ) at hu
    linarith only [hu, mul_nonneg ht hξ]
  have hsd : s ≤ 4 * (t + ξ) := by linarith only [hs', ht, hξ]
  have hsum : s * (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (s + ξ) * X.e j)) ≤
      4 * ((t + ξ) * X.B₀ i) := by
    simp only [B₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₁ := mul_le_mul_of_nonneg_right hsd (add_nonneg (X.d_nonneg j) (X.w_nonneg j))
    have h₂ := mul_le_mul_of_nonneg_right hse (X.e_nonneg j)
    change s * (X.d j + X.w j + (s + ξ) * X.e j) ≤ 4 * ((t + ξ) * (X.d j + t * X.e j + X.w j))
    linarith only [h₁,h₂]
  change s * (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (s + ξ) * X.e j)) + X.D i ≤
    4 * ((t + ξ) * X.B₀ i + X.D i)
  linarith only [hsum, X.D_nonneg i]

/-- At the receiver noise level the cost of the divergence is absorbed
by eight times the weak-observation constant. -/
theorem noise_le {C₀ : ℝ} (hC : 0 ≤ C₀) (h : X.Faint C₀) (i : V) (α β : ℝ) :
    let v := X.vertex i α β
    v.logN - (8 * C₀) * ((physicalT l + physicalXi l) * X.B₀ i + X.D i) ≤ v.hN := by
  let s := physicalT l / physicalR l
  have hs : 0 < s := div_pos X.reg.links.t_pos (physicalR_pos l)
  have hs' : s ≤ 2 * physicalT l := by
    rw [show s = _ from rfl, div_le_iff₀ (physicalR_pos l)]
    have hu := mul_le_mul_of_nonneg_left X.reg.r_lo X.reg.links.t_pos.le
    linarith only [hu, X.reg.links.t_pos]
  have hm : s ≤ 1 / (6 * ((Δ : ℝ) + 1)) := by
    refine hs'.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hw := mul_le_mul_of_nonneg_left X.reg.t_eps (by positivity : 0 ≤ (Δ : ℝ) + 1)
    linarith only [hw, X.reg.degree_eps]
  have hkl := (h i s hs hm).trans
    (mul_le_mul_of_nonneg_left (X.scaled_faint_budget hs.le hs' i) hC)
  have hu := h0_weak_noise_lower X.hq (X.L i) (Split.L_centered X i) (physicalR_pos l)
    X.reg.links.t_pos (Z := X.Z i) (spectralCap_posSemidef (by norm_num) (X.hH i))
    (spectralCap_le _ (X.hH i))
  refine le_trans (sub_le_sub_left ?_ _) hu
  change 2 * densityKL (mixtureDensity X.q (fun ω => Real.sqrt s • X.L i ω) 1)
    (gaussianDensity (1 + s • X.Z i)) ≤
    8 * C₀ * ((physicalT l + physicalXi l) * X.B₀ i + X.D i)
  linarith only [hkl]

end Experiment
end Networks.Heat
