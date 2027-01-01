import Networks.HeatDensityEnvelope
import Mathlib.Topology.Instances.Matrix

/-! Locally uniform bounds along a continuous positive definite covariance path. -/

noncomputable section

open Letters.Channel Matrix Filter
open scoped BigOperators Topology

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}
    {N : ℝ → Matrix (Fin n) (Fin n) ℝ} {u : ℝ}

/-- The compact unit sphere gives one neighborhood for all directions. -/
theorem exists_quadratic_uniform (hN : ContinuousAt N u) (h : (N u).PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in 𝓝 u, ∀ x : Space n,
      c * ‖x‖ ^ 2 ≤ quadratic (N v) x ∧ quadratic (N v) x ≤ K * ‖x‖ ^ 2 := by
  obtain ⟨c, hc, hlo⟩ := exists_quadratic_lower h
  obtain ⟨K, hK, hhi⟩ := exists_abs_quadratic_upper (N u)
  have he : ∀ᶠ A in 𝓝 (N u), ∀ x ∈ Metric.sphere (0 : Space n) 1,
      c / 2 < quadratic A x ∧ quadratic A x < K + 1 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hh : Continuous (fun z : Matrix (Fin n) (Fin n) ℝ × Space n =>
        quadratic z.1 z.2) := by
      unfold quadratic mulVec dotProduct
      fun_prop
    have hq := hh.tendsto (N u, x)
    have hl := hlo x
    have hr := (le_abs_self _).trans (hhi x)
    rw [hx, one_pow, mul_one] at hl hr
    exact (hq.eventually (eventually_gt_nhds (by change c / 2 < quadratic (N u) x; linarith))).and
      (hq.eventually (eventually_lt_nhds (by change quadratic (N u) x < K + 1; linarith)))
  refine ⟨c / 2, by positivity, K + 1, by positivity, ?_⟩
  filter_upwards [hN.eventually he] with v hv
  intro x
  by_cases hx : x = 0
  · simp [hx, quadratic]
  have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Space n) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have heq : quadratic (N v) x = quadratic (N v) (‖x‖⁻¹ • x) * ‖x‖ ^ 2 := by
    rw [mul_comm, ← quadratic_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_right (hv _ hm).1.le (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hv _ hm).2.le (sq_nonneg _)⟩

theorem eventually_posDef_of_isHermitian (hN : ContinuousAt N u) (h : (N u).PosDef)
    (hs : ∀ᶠ v in 𝓝 u, (N v).IsHermitian) : ∀ᶠ v in 𝓝 u, (N v).PosDef := by
  obtain ⟨c, hc, _, _, he⟩ := exists_quadratic_uniform hN h
  filter_upwards [hs, he] with v hv hq
  apply PosDef.of_dotProduct_mulVec_pos hv
  intro x hx
  let y : Space n := WithLp.toLp 2 x
  have hy : y ≠ 0 := by
    intro heq
    apply hx
    exact congrArg WithLp.ofLp heq
  have hypos := (mul_pos hc (pow_pos (norm_pos_iff.mpr hy) 2)).trans_le (hq y).1
  simpa [quadratic, y] using hypos

private theorem inv_path_continuousAt (hN : ContinuousAt N u) (h : (N u).PosDef) :
    ContinuousAt (fun v => (N v)⁻¹) u := by
  apply (continuousAt_matrix_inv (N u) _).comp hN
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ h.det_pos.ne'

private theorem exists_uniform_entries (hN : ContinuousAt N u) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ v in 𝓝 u, ∀ i j, |N v i j| ≤ M := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun ij : Fin n × Fin n => |N u ij.1 ij.2|
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have h : ContinuousAt (fun v => |N v i j|) u :=
    ((continuous_id.matrix_elem i j).continuousAt.comp hN).abs
  exact (h.eventually (eventually_lt_nhds (show |N u i j| < max B 0 + 1 from
    lt_of_le_of_lt ((hB (i, j)).trans (le_max_left _ _)) (lt_add_one _)))).mono fun _ hv => hv.le

private theorem exists_uniform_log_normalizer (hN : ContinuousAt N u) (h : (N u).PosDef) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ v in 𝓝 u, |Real.log (gaussianNormalizer (N v))| ≤ L := by
  have hd : ContinuousAt (fun v => (N v).det) u := continuous_id.matrix_det.continuousAt.comp hN
  have hn : ContinuousAt (fun v => gaussianNormalizer (N v)) u := by
    have hc : 0 < (2 * Real.pi) ^ n * (N u).det := mul_pos (by positivity) h.det_pos
    exact (continuousAt_const.mul hd).sqrt.inv₀ (Real.sqrt_pos.mpr hc).ne'
  let a := |Real.log (gaussianNormalizer (N u))|
  refine ⟨a + 1, by unfold a; positivity, ?_⟩
  exact ((hn.log (gaussianNormalizer_pos h).ne').abs.eventually
    (eventually_lt_nhds (lt_add_one a))).mono fun _ hv => hv.le

private theorem log_gaussianDensity_lower {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {K L R : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hq : ∀ x : Space n, quadratic H⁻¹ x ≤ K * ‖x‖ ^ 2)
    (hl : |Real.log (gaussianNormalizer H)| ≤ L)
    {m : Space n} (hm : ‖m‖ ^ 2 ≤ R) (y : Space n) :
    -((L + K * (1 + R)) * (1 + ‖y‖ ^ 2)) ≤ Real.log (gaussianDensity H (y - m)) := by
  rw [gaussianDensity, Real.log_mul (gaussianNormalizer_pos hH).ne'
    (Real.exp_pos _).ne', Real.log_exp]
  have hs : ‖y - m‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + R) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y m) 2
    nlinarith [sq_nonneg (‖y‖ - ‖m‖)]
  have hR := (sq_nonneg _).trans hm
  have hb := (hq (y - m)).trans (mul_le_mul_of_nonneg_left hs hK.le)
  linarith [(abs_le.mp hl).1, mul_nonneg hL.le (sq_nonneg ‖y‖),
    mul_nonneg (mul_nonneg hK.le hR) (sq_nonneg ‖y‖)]

/-- A common envelope for precision entries, the density and its logarithm.
The neighborhood is chosen before the observation point. -/
theorem exists_mixtureDensity_uniform {p : Ω → ℝ} (X : Ω → Space n)
    (hN : ContinuousAt N u) (hPD : ∀ᶠ v in 𝓝 u, (N v).PosDef)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 u,
      (∀ i j, |(N v)⁻¹ i j| ≤ C) ∧
      (∀ y : Space n, mixtureDensity p X (N v) y ≤ C * Real.exp (-c * ‖y‖ ^ 2)) ∧
      (∀ y : Space n, |Real.log (mixtureDensity p X (N v) y)| ≤ C * (1 + ‖y‖ ^ 2)) := by
  have h := hPD.self_of_nhds
  have hi := inv_path_continuousAt hN h
  obtain ⟨c, hc, K, hK, hq⟩ := exists_quadratic_uniform hi h.inv
  obtain ⟨M, hM, he⟩ := exists_uniform_entries hi
  obtain ⟨L, hL, hl⟩ := exists_uniform_log_normalizer hN h
  obtain ⟨R, hR⟩ := Finite.exists_le fun ω => ‖X ω‖ ^ 2
  let A := Real.exp L * Real.exp (c * R / 2)
  let B := L + K * (1 + R)
  let C := max M (max A B)
  have hMC : M ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hM.trans_le hMC
  refine ⟨c / 4, by positivity, C, hC, ?_⟩
  filter_upwards [hPD, hq, he, hl] with v hv hqv hev hlv
  have hdecay (y : Space n) :
      mixtureDensity p X (N v) y ≤ C * Real.exp (-(c / 4) * ‖y‖ ^ 2) := by
    let D := C * Real.exp (-(c / 4) * ‖y‖ ^ 2)
    calc
      mixtureDensity p X (N v) y ≤ ∑ ω, p ω * D := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        refine (gaussianDensity_shift_le hv hc.le (fun x => (hqv x).1) (X ω) y).trans ?_
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        refine le_trans ?_ hAC
        have hn := (Real.log_le_iff_le_exp (gaussianNormalizer_pos hv)).mp (abs_le.mp hlv).2
        exact mul_le_mul hn (Real.exp_le_exp.mpr (by
          linarith [mul_le_mul_of_nonneg_left (hR ω) hc.le])) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = D := by rw [← Finset.sum_mul, hp1, one_mul]
  refine ⟨fun i j => (hev i j).trans hMC, hdecay, fun y => ?_⟩
  have hpos := mixtureDensity_pos X hv hp hp1 y
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le hpos).mpr ?_, ?_⟩
  · let D := Real.exp (-(C * (1 + ‖y‖ ^ 2)))
    calc
      D = ∑ ω, p ω * D := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ mixtureDensity p X (N v) y := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
        apply (Real.le_log_iff_exp_le (gaussianDensity_pos hv _)).mp
        exact (neg_le_neg (mul_le_mul_of_nonneg_right hBC (by positivity))).trans
          (log_gaussianDensity_lower hv hK hL (fun x => (hqv x).2) hlv (hR ω) y)
  · have hs : -(c / 4) * ‖y‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hsmall := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hs) hC.le
    linarith [Real.log_le_sub_one_of_pos hpos, hdecay y, mul_nonneg hC.le (sq_nonneg ‖y‖)]

end Networks.Heat
