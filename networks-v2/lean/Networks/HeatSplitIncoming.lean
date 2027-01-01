import Networks.HeatSplitIncomingCap
import Networks.HeatSplitIncomingSmooth

/-! A weak individual observation of a first sender. The clipping price
and the divergence at unit noise are both attenuated by the weak gain
squared, uniformly over dimensions and finite posterior laws. -/

noncomputable section

namespace Networks.Heat

open CoreScore Matrix Letters.Channel
open scoped Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

/-- Scale the noisy first word by `√u` and supply the remaining
independent noise of variance `1 - u`. -/
theorem Experiment.faintA (j : V) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 2) :
    densityKL (mixtureDensity X.q (fun ω => Real.sqrt u • X.A j ω) 1)
      (gaussianDensity (1 + u • spectralCap (1 / 10) (X.hC j))) ≤
      4 * (u * (X.e j + X.w j)) := by
  let Y := spectralCap (1 / 10) (X.hC j)
  have hH : (1 + Y).PosDef :=
    PosDef.one.add_posSemidef (spectralCap_posSemidef (by norm_num) _)
  have hv : 0 < 1 - u := by linarith only [hu']
  have hsm := mixture_scaled_smooth_le (X.A j) PosDef.one hH X.hq.1 X.hq.2 (Real.sqrt u) hv
  have heq : u • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 - u) • 1 = 1 := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have heq' : u • (1 + Y) + (1 - u) • 1 = 1 + u • Y := by
    rw [smul_add, add_right_comm, heq]
  rw [Real.sq_sqrt hu.le, heq, heq'] at hsm
  have hmul : u * ‖1 + Y‖ / (1 - u) ≤ 4 * u := by
    apply (div_le_iff₀ hv).mpr
    have hc : ‖1 + Y‖ ≤ 2 := incoming_cap_norm (X.hC j)
    linarith only [mul_le_mul_of_nonneg_left hc hu.le, mul_le_mul_of_nonneg_left hu' hu.le]
  have hkl : 0 ≤ densityKL (mixtureDensity X.q (X.A j) 1)
      (gaussianDensity (1 + Y)) := by
    simpa only [sub_zero] using
      mixtureDensity_gaussian_KL_nonneg (X.A j) 0 PosDef.one hH X.hq.1 X.hq.2
  have hw : 0 ≤ X.w j := spectralExcess_nonneg _ _
  have hprice : densityKL (mixtureDensity X.q (X.A j) 1)
      (gaussianDensity (1 + Y)) ≤ X.e j + X.w j :=
    (X.incoming_cap_price j).trans (add_le_add_right (half_le_self hw) _)
  refine hsm.trans ?_
  rw [← mul_assoc 4 u _]
  exact mul_le_mul hmul hprice hkl (by positivity)

/-- The single constant used by the local noise-splitting estimate. -/
theorem exists_faintA :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ}
      {ε T : ℝ} {l : CoreScore.Links} (X : Experiment V n Δ ε l T) (j : V) (u : ℝ),
      0 < u → u ≤ 1 / 6 →
      densityKL (mixtureDensity X.q (fun ω => Real.sqrt u • X.A j ω) 1)
        (gaussianDensity (1 + u • spectralCap (1 / 10) (X.hC j))) ≤
        C * (u * (X.e j + X.w j)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro V _ _ n Δ ε T l X j u hu hu'
  exact X.faintA j u hu (hu'.trans (by norm_num))

end Networks.Heat

