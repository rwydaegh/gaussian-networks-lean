import Networks.HeatCrossBudget
import Networks.HeatCrossFinite
import Networks.HeatCrossMatrix
import Networks.HeatCrossResolvent
import Networks.HeatSpectral

/-! The three cross terms of the Gaussian heat comparison. -/

noncomputable section

open Letters.Channel Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Networks.Heat

variable {Ω U W : Type*} [Fintype Ω] [Fintype U] [Fintype W] {n : ℕ}

private theorem cross_apply_norm {M : Matrix (Fin n) (Fin n) ℝ} {a : ℝ} (h : ‖M‖ ≤ a) :
    ∀ x : Space n, ‖M.toEuclideanLin x‖ ≤ a * ‖x‖ := by
  intro x
  exact (M.l2_opNorm_mulVec x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

set_option maxHeartbeats 3200000 in
/-- The budget in the Gaussian cross estimate. The two labels encode the direct
word and the other words in its neighborhood. -/
theorem gaussian_cross_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → U) (rest : Ω → W) (a : U → Space n) (b l : W → Space n)
    (hA : mean p (a ∘ observe) = 0) (hB : mean p (b ∘ rest) = 0)
    (hL : mean p (l ∘ rest) = 0)
    (E K : Matrix (Fin n) (Fin n) ℝ)
    (hE : E.PosSemidef) (hEE : E * E = E) (hCE : Commute (covariance p (a ∘ observe)) E)
    (hK : K.PosSemidef) (hKcap : (1 - K).PosSemidef)
    (hTK : (covariance p (l ∘ rest) - K).PosSemidef)
    (hBcov : ((2 : ℝ) • covariance p (l ∘ rest) - covariance p (b ∘ rest)).PosSemidef)
    {t θ s σ ε D B₀ P Ltail : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hθ : 0 < θ) (hg1 : t * θ ≤ 1)
    (hs : 1 / 2 ≤ s) (hσ : 0 < σ) (hε : σ = ε * Real.sqrt (t * θ))
    (hD : 0 ≤ D) (hB₀ : 0 ≤ B₀) (hP : 0 ≤ P) (hLtail : 0 ≤ Ltail)
    (hTail : (covariance p (l ∘ rest) - K).trace ≤ Ltail * B₀)
    (hPa : weightedL2 p (fun ω => meanGiven p rest (a ∘ observe) (rest ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D))
    (hPb : weightedL2 p (fun ω => meanGiven p observe (b ∘ rest) (observe ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D))
    (hPl : weightedL2 p (fun ω => meanGiven p observe (l ∘ rest) (observe ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D)) :
    let C := covariance p (a ∘ observe)
    let S := covariance p (b ∘ rest)
    let T := covariance p (l ∘ rest)
    let N := (1 + C + S)⁻¹
    let M := (s • 1 + C + t • K)⁻¹
    let F := B₀ + t * θ * (((1 - E) * C).trace + (E * T).trace)
    |crossAverage p (a ∘ observe) (fun ω => N.toEuclideanLin (b (rest ω)))| +
      |crossAverage p (a ∘ observe) (fun ω => M.toEuclideanLin (l (rest ω)))| +
      |crossAverage p (a ∘ observe) (fun ω => (M ^ 2).toEuclideanLin (l (rest ω)))| ≤
        6 * P * (4 + (544 + 16 * Ltail)) * ε * (F + D / σ ^ 2) := by
  let C := covariance p (a ∘ observe)
  let S := covariance p (b ∘ rest)
  let T := covariance p (l ∘ rest)
  let N := (1 + C + S)⁻¹
  let H := s • (1 : Matrix (Fin n) (Fin n) ℝ) + C
  let R := H⁻¹
  let M := (H + t • K)⁻¹
  let Bpred := P * (σ * Real.sqrt B₀ + Real.sqrt D)
  let Aoff := ((1 - E) * C).trace
  let overlap := (E * T).trace
  let F := B₀ + (t * θ) * (Aoff + overlap)
  let er := 544 + 16 * Ltail
  have hc : C.PosSemidef := covariance_posSemidef p _ hp
  have hS : S.PosSemidef := covariance_posSemidef p _ hp
  have hT : T.PosSemidef := covariance_posSemidef p _ hp
  have hNg : (1 + C + S).PosDef := (PosDef.one.add_posSemidef hc).add_posSemidef hS
  have hN : N.IsHermitian := hNg.inv.isHermitian
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hg := cross_shift_posDef s hspos hc
  have hMg : (H + t • K).PosDef := hg.add_posSemidef (hK.smul ht.le)
  have hM : M.IsHermitian := hMg.inv.isHermitian
  have hM2 : (M ^ 2).IsHermitian := hM.pow 2
  have hNnorm : ‖N‖ ≤ 1 := by
    simpa only [one_smul, inv_one, ← add_assoc] using
      cross_resolvent_norm_le (s := 1) zero_lt_one (hc.add hS)
  have hninv : s⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hs).trans_eq
    (by norm_num)
  have hMn : ‖M‖ ≤ s⁻¹ := by
    simpa only [M, H, add_assoc] using
      cross_resolvent_norm_le hspos (hc.add (hK.smul ht.le))
  have hMnorm : ‖M‖ ≤ 2 := hMn.trans hninv
  have hRnorm : ‖R‖ ≤ 2 := (cross_resolvent_norm_le hspos hc).trans hninv
  have hM2norm : ‖M ^ 2‖ ≤ 4 := by
    calc
      _ ≤ ‖M‖ ^ 2 := by simpa only [pow_two] using norm_mul_le M M
      _ ≤ _ := by nlinarith only [hMnorm, norm_nonneg M]
  have hRE : Commute R E := cross_resolvent_commute hspos hc hCE
  have hres : M - R = (-t) • (M * K * R) :=
    cross_resolvent_sub H K t hg.det_pos.ne'.isUnit hMg.det_pos.ne'.isUnit
  have heL := cross_resolvent_projected_energy hK hTK (Matrix.le_iff.mpr hKcap)
    hE.isHermitian hEE hRE hMnorm hRnorm ht.le ht1 hres
  have hAoff : power p (fun ω => a (observe ω) - E.toEuclideanLin (a (observe ω))) = Aoff :=
    cross_complementary_power p (a ∘ observe) hA hE.isHermitian hEE
  have hOff0 : 0 ≤ Aoff := by
    rw [← hAoff]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)
  have hov0 : 0 ≤ overlap := Lupin.trace_product_nonneg hE hT
  have hgpos : 0 < t * θ := mul_pos ht hθ
  have hbudget : Aoff ≤ F / (t * θ) ∧ overlap + B₀ ≤ F / (t * θ) :=
    cross_energy_budget hB₀ hgpos hg1 hOff0 hov0
  have hBF : B₀ ≤ F := le_add_of_nonneg_right
    (mul_nonneg hgpos.le (add_nonneg hOff0 hov0))
  have her : 0 ≤ er := by dsimp [er]; positivity
  have hbtrace : (E * S).trace ≤ 2 * overlap := by
    have := Lupin.trace_product_nonneg hE hBcov
    simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul] at this
    exact sub_nonneg.mp this
  have hBproj :
      power p (fun ω => E.toEuclideanLin (N.toEuclideanLin (b (rest ω)))) ≤ 2 * overlap := by
    calc
      _ = _ := cross_projected_power p (b ∘ rest) hB hE.isHermitian hN
      _ ≤ _ := (cross_direct_trace_le hc hS hE hEE hCE).trans hbtrace
  have hLproj :
      power p (fun ω => E.toEuclideanLin (M.toEuclideanLin (l (rest ω)))) ≤
        544 * overlap + 16 * (T - K).trace := by
    calc
      _ = _ := cross_projected_power p (l ∘ rest) hL hE.isHermitian hM
      _ ≤ _ := heL.1
  have hL2proj :
      power p (fun ω => E.toEuclideanLin ((M ^ 2).toEuclideanLin (l (rest ω)))) ≤
        544 * overlap + 16 * (T - K).trace := by
    calc
      _ = _ := cross_projected_power p (l ∘ rest) hL hE.isHermitian hM2
      _ ≤ _ := heL.2
  have htail0 : 0 ≤ (T - K).trace := hTK.trace_nonneg
  have hCommon {v : ℝ} (hv : v ≤ 544 * overlap + 16 * (T - K).trace) :
      v ≤ er ^ 2 * (F / (t * θ)) := by
    have htail := mul_le_mul_of_nonneg_left hTail (show (0 : ℝ) ≤ 16 by norm_num)
    have hlow : 1 ≤ er := by dsimp [er]; linarith
    have hsquare : er ≤ er ^ 2 := by nlinarith only [mul_nonneg her (sub_nonneg.mpr hlow)]
    calc
      _ ≤ 544 * overlap + 16 * (T - K).trace := hv
      _ ≤ er * (overlap + B₀) := by
        dsimp only [er]
        nlinarith only [htail, mul_nonneg hLtail hov0, hB₀]
      _ ≤ er ^ 2 * (F / (t * θ)) :=
        mul_le_mul hsquare hbudget.2 (add_nonneg hov0 hB₀) (sq_nonneg _)
  let z : Fin 3 → ℝ := ![
    crossAverage p (a ∘ observe) (fun ω => N.toEuclideanLin (b (rest ω))),
    crossAverage p (a ∘ observe) (fun ω => M.toEuclideanLin (l (rest ω))),
    crossAverage p (a ∘ observe) (fun ω => (M ^ 2).toEuclideanLin (l (rest ω)))]
  let v : Fin 3 → ℝ := ![
    power p (fun ω => E.toEuclideanLin (N.toEuclideanLin (b (rest ω)))),
    power p (fun ω => E.toEuclideanLin (M.toEuclideanLin (l (rest ω)))),
    power p (fun ω => E.toEuclideanLin ((M ^ 2).toEuclideanLin (l (rest ω))))]
  have hv (j : Fin 3) : v j ≤ er ^ 2 * (F / (t * θ)) := by
    fin_cases j
    · exact hCommon (hBproj.trans (by linarith only [hov0, htail0]))
    · exact hCommon hLproj
    · exact hCommon hL2proj
  have hz (j : Fin 3) : |z j| ≤ Bpred * (4 * Real.sqrt Aoff + Real.sqrt (v j)) := by
    rw [← hAoff]
    fin_cases j
    · exact abs_crossAverage_toEuclideanLin_le p hp observe rest a b
        E N hE.isHermitian 4 Bpred (by norm_num)
        (cross_apply_norm (hNnorm.trans (by norm_num))) hPa hPb
    · exact abs_crossAverage_toEuclideanLin_le p hp observe rest a l
        E M hE.isHermitian 4 Bpred (by norm_num)
        (cross_apply_norm (hMnorm.trans (by norm_num))) hPa hPl
    · exact abs_crossAverage_toEuclideanLin_le p hp observe rest a l
        E (M ^ 2) hE.isHermitian 4 Bpred (by norm_num)
        (cross_apply_norm hM2norm) hPa hPl
  exact three_cross_budget z v hB₀ hD hBF hgpos hσ hε hP her hbudget.1 hv hz

/-- The paper's spectral projection and cap supply the matrix hypotheses in
`gaussian_cross_le`. The tail and prediction estimates enter through their budgets. -/
theorem gaussian_cross_spectral_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → U) (rest : Ω → W) (a : U → Space n) (b l : W → Space n)
    (hA : mean p (a ∘ observe) = 0) (hB : mean p (b ∘ rest) = 0)
    (hL : mean p (l ∘ rest) = 0)
    (hBcov : ((2 : ℝ) • covariance p (l ∘ rest) - covariance p (b ∘ rest)).PosSemidef)
    {t θ s σ ε D B₀ P Ltail Q : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hθ : 0 < θ) (hg1 : t * θ ≤ 1)
    (hs : 1 / 2 ≤ s) (hσ : 0 < σ) (hε : σ = ε * Real.sqrt (t * θ))
    (hD : 0 ≤ D) (hB₀ : 0 ≤ B₀) (hP : 0 ≤ P) (hLtail : 0 ≤ Ltail)
    (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hTail : (covariance p (l ∘ rest) -
      spectralCap Q (covariance_posSemidef p (l ∘ rest) hp)).trace ≤ Ltail * B₀)
    (hPa : weightedL2 p (fun ω => meanGiven p rest (a ∘ observe) (rest ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D))
    (hPb : weightedL2 p (fun ω => meanGiven p observe (b ∘ rest) (observe ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D))
    (hPl : weightedL2 p (fun ω => meanGiven p observe (l ∘ rest) (observe ω)) ≤
      P * (σ * Real.sqrt B₀ + Real.sqrt D)) :
    let C := covariance p (a ∘ observe)
    let S := covariance p (b ∘ rest)
    let T := covariance p (l ∘ rest)
    let E := Lupin.thresholdAt θ (covariance_posSemidef p (a ∘ observe) hp)
    let K := spectralCap Q (covariance_posSemidef p (l ∘ rest) hp)
    let N := (1 + C + S)⁻¹
    let M := (s • 1 + C + t • K)⁻¹
    let F := B₀ + t * θ * (((1 - E) * C).trace + (E * T).trace)
    |crossAverage p (a ∘ observe) (fun ω => N.toEuclideanLin (b (rest ω)))| +
      |crossAverage p (a ∘ observe) (fun ω => M.toEuclideanLin (l (rest ω)))| +
      |crossAverage p (a ∘ observe) (fun ω => (M ^ 2).toEuclideanLin (l (rest ω)))| ≤
        6 * P * (4 + (544 + 16 * Ltail)) * ε * (F + D / σ ^ 2) := by
  have hc := covariance_posSemidef p (a ∘ observe) hp
  have hT := covariance_posSemidef p (l ∘ rest) hp
  let E := Lupin.thresholdAt θ hc
  let K := spectralCap Q hT
  have hcap : (1 - K).PosSemidef := by
    have hIQ : ((1 : Matrix (Fin n) (Fin n) ℝ) - Q • 1).PosSemidef := by
      have hOne : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one
      simpa only [sub_smul, one_smul] using hOne.smul (sub_nonneg.mpr hQ1)
    simpa only [sub_add_sub_cancel] using hIQ.add (spectralCap_le_identity Q hT)
  exact gaussian_cross_le p hp observe rest a b l hA hB hL E K
    (Lupin.thresholdAt_psd θ hc) (Lupin.thresholdAt_projector θ hc).2
    (thresholdAt_commute θ hc).symm (spectralCap_posSemidef hQ hT) hcap
    (spectralCap_le Q hT) hBcov ht ht1 hθ hg1 hs hσ hε hD hB₀ hP hLtail hTail hPa hPb hPl

end Networks.Heat
