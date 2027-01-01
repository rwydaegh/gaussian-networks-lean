import Networks.HeatDensityEntropy
import Networks.HeatExperiment
import Networks.HeatSpectral
import Networks.HeatSpectralOrdered
import Networks.HeatCrossResolvent

/-! The reference divergences after capping the two input covariances. -/

noncomputable section

namespace Networks.Heat

open Matrix Letters.Channel
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem logDet_le_of_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hAB : A ≤ B) :
    Real.log A.det ≤ Real.log B.det := by
  apply Real.log_le_log hA.det_pos
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hB.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Finset.prod_le_prod₀ (fun i _ => (hA.eigenvalues_pos i).le) fun i _ =>
    eigenvalues_le_of_sub_posSemidef hA.isHermitian hB.isHermitian (Matrix.le_iff.mp hAB) i

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {p : Ω → ℝ}
variable {N H R C S : Matrix (Fin n) (Fin n) ℝ} {a q : ℝ}

/-- The increase in divergence when the positive definite reference decreases.
The actual second moment is bounded above by `a` times the old reference. -/
theorem densityKL_le_of_reference_decrease (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hX : mean p X = 0)
    (hN : N.PosDef) (hH : H.PosDef) (hR : R.PosDef)
    (hR₁ : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ R) (hRH : R ≤ H)
    (hM : covariance p X + N ≤ a • H) (ha : 0 ≤ a) :
    densityKL (mixtureDensity p X N) (gaussianDensity R) ≤
      densityKL (mixtureDensity p X N) (gaussianDensity H) + (a / 2) * (H - R).trace := by
  have hK := heat_reference X hN hR hp hp1 hX
  have hL := heat_reference X hN hH hp hp1 hX
  rw [mul_sub, trace_sub, nonsing_inv_mul _ hR.det_pos.ne'.isUnit] at hK
  rw [mul_sub, trace_sub, nonsing_inv_mul _ hH.det_pos.ne'.isUnit] at hL
  have hI : (R⁻¹ - H⁻¹).PosSemidef :=
    Matrix.le_iff.mp (cross_inv_antitone_of_posDef hR hH hRH)
  have htrace := Lupin.trace_product_nonneg hI (Matrix.le_iff.mp hM)
  have hrel : (R⁻¹ - H⁻¹) * H = R⁻¹ * (H - R) := by
    rw [sub_mul, mul_sub, nonsing_inv_mul _ hH.det_pos.ne'.isUnit,
      nonsing_inv_mul _ hR.det_pos.ne'.isUnit]
  rw [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, hrel, sub_mul, trace_sub] at htrace
  have hInvR : (R⁻¹ : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
    simpa only [inv_one] using cross_inv_antitone_of_posDef PosDef.one hR hR₁
  have htrR := Lupin.trace_product_nonneg (Matrix.le_iff.mp hInvR) (Matrix.le_iff.mp hRH)
  rw [sub_mul, one_mul, trace_sub] at htrR
  have hscale := mul_le_mul_of_nonneg_left (sub_nonneg.mp htrR) ha
  have hsign := logDet_le_of_posDef hR hH hRH
  linarith only [hK, hL, htrace, hscale, hsign]

private theorem covariance_pair_parallelogram (A B : Ω → Space n) :
    covariance p (fun ω => A ω + B ω) + covariance p (fun ω => A ω - B ω) =
      (2 : ℝ) • (covariance p A + covariance p B) := by
  have hplus (ω : Ω) : center p (fun ω => A ω + B ω) ω = center p A ω + center p B ω := by
    ext i
    simp only [center_apply, PiLp.add_apply, mean_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hminus (ω : Ω) : center p (fun ω => A ω - B ω) ω = center p A ω - center p B ω := by
    ext i
    simp only [center_apply, PiLp.sub_apply, mean_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  ext i j
  simp only [covariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hplus, hminus,
    PiLp.add_apply, PiLp.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- This second-moment cap holds for all dependence between the two words. -/
theorem cappedY_moment_le (A B : Ω → Space n) (hp : ∀ ω, 0 ≤ p ω) :
    covariance p (fun ω => A ω + B ω) + 1 ≤
      (2 : ℝ) • (1 + covariance p A + covariance p B) := by
  apply Matrix.le_iff.mpr
  rw [add_assoc (1 : Matrix (Fin n) (Fin n) ℝ), smul_add,
    ← covariance_pair_parallelogram (p := p) A B]
  convert (PosSemidef.one.add (covariance_posSemidef p (fun ω => A ω - B ω) hp)) using 1
  rw [two_smul]
  abel

private theorem unit_add_posDef (hC : C.PosSemidef) : (1 + C).PosDef :=
  PosDef.one.add_posSemidef hC

private theorem unit_add_le (hC : C.PosSemidef) : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 + C := by
  exact le_add_of_nonneg_right hC.nonneg

theorem cappedY_reference_norm_le (hq : 0 ≤ q) (hC : C.PosSemidef) (hS : S.PosSemidef) :
    ‖1 + spectralCap q hC + spectralCap q hS‖ ≤ 1 + 2 * q := by
  apply cross_opNorm_le_of_psd_le_smul_one (by positivity)
  · exact (PosSemidef.one.add (spectralCap_posSemidef hq hC)).add (spectralCap_posSemidef hq hS)
  · have hc := Matrix.le_iff.mpr (spectralCap_le_identity q hC)
    have hs := Matrix.le_iff.mpr (spectralCap_le_identity q hS)
    calc
      _ ≤ 1 + q • (1 : Matrix (Fin n) (Fin n) ℝ) + q • 1 :=
        add_le_add (add_le_add le_rfl hc) hs
      _ = _ := by module

theorem cappedW_reference_norm_le (hq : 0 ≤ q) (hC : C.PosSemidef) :
    ‖1 + spectralCap q hC‖ ≤ 1 + q := by
  apply cross_opNorm_le_of_psd_le_smul_one (by positivity)
  · exact PosSemidef.one.add (spectralCap_posSemidef hq hC)
  · have hc := Matrix.le_iff.mpr (spectralCap_le_identity q hC)
    calc
      _ ≤ 1 + q • (1 : Matrix (Fin n) (Fin n) ℝ) := add_le_add le_rfl hc
      _ = _ := by module

/-- Capping the separate input covariances increases the divergence of Y
by at most twice the total excess. -/
theorem cappedY_KL_le (A B : Ω → Space n) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0) (hB : mean p B = 0) (hq : 0 ≤ q) :
    let hC := covariance_posSemidef p A hp
    let hS := covariance_posSemidef p B hp
    densityKL (mixtureDensity p (fun ω => A ω + B ω) 1)
      (gaussianDensity (1 + spectralCap q hC + spectralCap q hS)) ≤
        dLoss p A B + 2 * spectralExcess q (hC.add hS) := by
  intro hC hS
  have hm : mean p (fun ω => A ω + B ω) = 0 := by
    ext i
    change (∑ ω, p ω * (A ω i + B ω i)) = 0
    rw [show (∑ ω, p ω * (A ω i + B ω i)) = mean p A i + mean p B i by
      simp only [mul_add, Finset.sum_add_distrib, mean_apply]]
    simp [hA, hB]
  have hH := (unit_add_posDef hC).add_posSemidef hS
  have hc := spectralCap_posSemidef hq hC
  have hs := spectralCap_posSemidef hq hS
  have hR := (unit_add_posDef hc).add_posSemidef hs
  have hR₁ := (unit_add_le hc).trans (le_add_of_nonneg_right hs.nonneg)
  have hRH := add_le_add (add_le_add (show (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 from le_rfl)
      (Matrix.le_iff.mpr (spectralCap_le q hC)))
    (Matrix.le_iff.mpr (spectralCap_le q hS))
  have h := densityKL_le_of_reference_decrease _ hp hp1 hm PosDef.one hH hR hR₁ hRH
    (cappedY_moment_le A B hp) (by norm_num : (0 : ℝ) ≤ 2)
  have he : (1 + covariance p A + covariance p B - (1 + spectralCap q hC + spectralCap q hS)) =
      (covariance p A - spectralCap q hC) + (covariance p B - spectralCap q hS) := by abel
  rw [he, trace_add, trace_sub_spectralCap, trace_sub_spectralCap] at h
  have hca := spectralExcess_mono q hC (hC.add hS)
    (le_iff.mp (le_add_of_nonneg_right hS.nonneg))
  have hsa := spectralExcess_mono q hS (hC.add hS)
    (le_iff.mp (le_add_of_nonneg_left hC.nonneg))
  unfold dLoss
  linarith only [h, hca, hsa]

/-- Capping the first input covariance increases the divergence of W
by at most twice the total excess. -/
theorem cappedW_KL_le (A B : Ω → Space n) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0) (hq : 0 ≤ q) :
    let hC := covariance_posSemidef p A hp
    let hS := covariance_posSemidef p B hp
    densityKL (mixtureDensity p A 1) (gaussianDensity (1 + spectralCap q hC)) ≤
      eLoss p A + 2 * spectralExcess q (hC.add hS) := by
  intro hC hS
  have hc := spectralCap_posSemidef hq hC
  have hRH := add_le_add (show (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 from le_rfl)
      (Matrix.le_iff.mpr (spectralCap_le q hC))
  have hM : covariance p A + 1 ≤ (1 : ℝ) • (1 + covariance p A) := by
    rw [one_smul, add_comm]
  have h := densityKL_le_of_reference_decrease A hp hp1 hA PosDef.one
    (unit_add_posDef hC) (unit_add_posDef hc) (unit_add_le hc) hRH hM (by norm_num)
  rw [show 1 + covariance p A - (1 + spectralCap q hC) =
    covariance p A - spectralCap q hC by abel, trace_sub_spectralCap] at h
  have hca := spectralExcess_mono q hC (hC.add hS)
    (le_iff.mp (le_add_of_nonneg_right hS.nonneg))
  have hw := spectralExcess_nonneg q (hC.add hS)
  unfold eLoss
  linarith only [h, hca, hw]

namespace Experiment

open CoreScore

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

theorem cappedY_KL_le (i : V) :
    densityKL (mixtureDensity X.q (fun ω => X.A i ω + X.B i ω) 1)
      (gaussianDensity (1 + spectralCap (1 / 10) (X.hC i) + spectralCap (1 / 10) (X.hS i))) ≤
        X.d i + 2 * X.w i :=
  Heat.cappedY_KL_le (X.A i) (X.B i) X.hq.1 X.hq.2 (X.A_centered i) (X.B_centered i)
    (by norm_num)

theorem cappedW_KL_le (i : V) :
    densityKL (mixtureDensity X.q (X.A i) 1)
      (gaussianDensity (1 + spectralCap (1 / 10) (X.hC i))) ≤ X.e i + 2 * X.w i :=
  Heat.cappedW_KL_le (X.A i) (X.B i) X.hq.1 X.hq.2 (X.A_centered i) (by norm_num)

theorem cappedY_reference_norm_le (i : V) :
    ‖1 + spectralCap (1 / 10) (X.hC i) + spectralCap (1 / 10) (X.hS i)‖ ≤ 6 / 5 := by
  convert Heat.cappedY_reference_norm_le (q := 1 / 10) (by norm_num) (X.hC i) (X.hS i) using 1
  norm_num

theorem cappedW_reference_norm_le (i : V) :
    ‖1 + spectralCap (1 / 10) (X.hC i)‖ ≤ 11 / 10 := by
  convert Heat.cappedW_reference_norm_le (q := 1 / 10) (by norm_num) (X.hC i) using 1
  norm_num

end Experiment

end Networks.Heat
