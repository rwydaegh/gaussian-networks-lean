import Networks.HeatCross
import Networks.HeatDensityOutput
import Networks.HeatSplitCov
import Networks.HeatPredict

/-! The cross estimates for the centered heat experiment. -/

noncomputable section

namespace Networks.Heat.Experiment

open CoreScore Lupin LupinDiscrete Matrix Letters.Channel HeatPosterior

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}

variable (X : Experiment V n Δ ε link T)

/-- The three bounds on the predicted words required by the cross comparison. -/
def CrossPredictions (P : ℝ) : Prop :=
  ∀ i : V,
    let g : X.Atom → Alphabet X.S (i, false) := fun ω => ω (i,false)
    let rest := proj id ((senders X.E i).erase (i,false))
    let budget := P * (sigma ε link T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i))
    predictedL2 X.q rest (X.A i) ≤ budget ∧
      predictedL2 X.q g (X.B i) ≤ budget ∧ predictedL2 X.q g (X.L i) ≤ budget

/-- The three Gaussian reference cross terms for each receiver. -/
def Cross (K : ℝ) : Prop :=
  ∀ (i : V) (s : ℝ), 1 / 2 ≤ s →
    let N := (1 + X.C i + X.S₂ i)⁻¹
    let M := (s • 1 + X.C i + physicalT link • X.Z i)⁻¹
    |crossAverage X.q (X.A i) (fun ω => N.toEuclideanLin (X.B i ω))| +
      |crossAverage X.q (X.A i) (fun ω => M.toEuclideanLin (X.L i ω))| +
      |crossAverage X.q (X.A i) (fun ω => (M ^ 2).toEuclideanLin (X.L i ω))| ≤
        K * ε * X.Fstar i

private theorem cross_w_sum_le (i : V) :
    (∑ j ∈ neighborhood X.E i, X.w j) ≤ X.B₀ i := by
  apply Finset.sum_le_sum
  intro j _
  exact le_add_of_nonneg_left (add_nonneg (X.d_nonneg j)
    (mul_nonneg X.reg.links.t_pos.le (X.e_nonneg j)))

private theorem cross_B₀_nonneg (i : V) : 0 ≤ X.B₀ i :=
  (Finset.sum_nonneg fun j _ =>
    spectralExcess_nonneg (1 / 10) ((X.hC j).add (X.hS j))).trans (cross_w_sum_le X i)

private theorem cross_Bcov (i : V) :
    ((2 : ℝ) • X.H i - X.S₂ i).PosSemidef := by
  let T₀ := X.S₂ i + incomingCovariance (incoming X.E) (physicalXi link) X.C i
  have hS₀ : (T₀ - X.S₂ i).PosSemidef := by
    simpa only [T₀, add_sub_cancel_left] using
      incomingCovariance_posSemidef (incoming X.E) X.reg.links.xi_pos.le X.hC i
  exact cross_direct_covariance_le_twice (X.hS i) hS₀ (X.covariance_bounds i).1
    ((by norm_num : (1 / 2 : ℝ) ≤ 99 / 100).trans X.reg.contraction_lo)

/-- The excess covariance beyond the interference cap fits the neighborhood budget. -/
theorem cross_tail (i : V) : (X.H i - X.Z i).trace ≤ 2 * X.B₀ i := by
  let κ := contraction Δ ε link T
  have hκlo : 99 / 100 ≤ κ := X.reg.contraction_lo
  have hκhi : κ ≤ 1 := X.reg.contraction_hi
  have hκ₂ : 0 ≤ 2 - κ := by linarith
  have hQ : (2 - κ) * (1 / 10) * (1 + (Δ : ℝ) * physicalXi link) ≤ 3 / 20 := by
    have hκ' : (2 - κ) * (1 / 10) ≤ (101 / 100 : ℝ) * (1 / 10) := by linarith
    have hξ' : 1 + (Δ : ℝ) * physicalXi link ≤ 11 / 10 := by linarith [X.reg.degree_xi]
    have hξ₀ : 0 ≤ 1 + (Δ : ℝ) * physicalXi link :=
      add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) X.reg.links.xi_pos.le)
    exact (mul_le_mul hκ' hξ' hξ₀ (by norm_num)).trans (by norm_num)
  have hc := (X.covariance_bounds i).2
  have hc' : ((2 - κ) • (X.S₂ i + ∑ j ∈ incoming X.E i, physicalXi link • X.C j) -
    X.H i).PosSemidef := by
    simpa only [incomingCovariance, Finset.smul_sum, κ] using hc
  have hTail :=
    covarianceTail_le_neighborhood X.hE i (q := 1 / 10) (Q := 3 / 20) X.hC X.hS (X.hH i)
      (by norm_num) X.reg.links.xi_pos.le (X.reg.xi_eps.trans X.reg.eps_one) hκ₂ hQ hc'
  exact hTail.trans (mul_le_mul (by linarith) (cross_w_sum_le X i)
    (Finset.sum_nonneg fun j _ =>
      spectralExcess_nonneg (1 / 10) ((X.hC j).add (X.hS j))) (by norm_num))

set_option maxHeartbeats 3500000 in
/-- The actual graph experiment needs only estimates for the three conditional means. -/
theorem cross_of_predictions {P : ℝ} (hP : 0 ≤ P) (hpred : X.CrossPredictions P) :
    X.Cross (3480 * P) := by
  classical
  intro i s hs
  let J := (senders X.E i).erase (i,false)
  let rest : X.Atom → ∀ j : J, Alphabet X.S j := proj id J
  let observe : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
  have hBi : (i,true) ∈ J := by simp [J, senders, neighborhood]
  have hAi (j : V) (hj : j ∈ incoming X.E i) : (j,false) ∈ J := by
    have hne : j ≠ i := fun h => X.hE.loopless i (mem_incoming.mp (h ▸ hj))
    simp [J, hne, senders, neighborhood, hj]
  let a := X.emit (i,false)
  let b (u : ∀ j : J, Alphabet X.S j) := X.emit (i,true) (u ⟨(i,true), hBi⟩)
  let f (u : ∀ j : J, Alphabet X.S j) := b u +
    ∑ j ∈ (incoming X.E i).attach,
      Real.sqrt (physicalXi link) • X.emit (j.1,false) (u ⟨(j.1,false), hAi j.1 j.2⟩)
  have ha : a ∘ observe = X.A i := rfl
  have hb : b ∘ rest = X.B i := rfl
  have hf : f ∘ rest = X.L i := by
    funext ω
    change X.B i ω + (∑ j ∈ (incoming X.E i).attach, Real.sqrt (physicalXi link) • X.A j ω)
      = X.L i ω
    exact congrArg (X.B i ω + ·) (Finset.sum_attach (incoming X.E i)
      (fun j => Real.sqrt (physicalXi link) • X.A j ω))
  have hA : mean X.q (a ∘ observe) = 0 := by rw [ha]; exact X.A_centered i
  have hB : mean X.q (b ∘ rest) = 0 := by rw [hb]; exact X.B_centered i
  have hL : mean X.q (f ∘ rest) = 0 := by rw [hf]; exact Split.L_centered X i
  have hBcov : ((2 : ℝ) • covariance X.q (f ∘ rest) - covariance X.q (b ∘ rest)).PosSemidef := by
    rw [hf, hb]
    exact cross_Bcov X i
  have ht1 : physicalT link ≤ 1 := X.reg.t_small.trans (by norm_num)
  have hg1 : physicalT link * T ≤ 1 := by
    simpa only [one_mul] using mul_le_mul ht1 (X.reg.contact_le.trans (by norm_num : (1 / 100 : ℝ) ≤ 1))
      X.reg.contact.le (zero_le_one' ℝ)
  have hCE : Commute (covariance X.q (a ∘ observe)) (X.P i) := by
    rw [ha]
    exact (thresholdAt_commute T (X.hC i)).symm
  have hK : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
  have hKcap : (1 - X.Z i).PosSemidef := by
    have hOne : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one
    have hIQ : ((1 : Matrix (Fin n) (Fin n) ℝ) - (3 / 20 : ℝ) • 1).PosSemidef := by
      simpa only [sub_smul, one_smul] using hOne.smul (by norm_num : (0 : ℝ) ≤ 1 - 3 / 20)
    simpa only [Z, sub_add_sub_cancel] using hIQ.add (spectralCap_le_identity (3 / 20) (X.hH i))
  have hTK : (covariance X.q (f ∘ rest) - X.Z i).PosSemidef := by
    rw [hf]
    exact spectralCap_le (3 / 20) (X.hH i)
  have hTail : (covariance X.q (f ∘ rest) - X.Z i).trace ≤ 2 * X.B₀ i := by
    rw [hf]
    exact cross_tail X i
  obtain ⟨hPa, hPb, hPl⟩ := hpred i
  have hPa' : weightedL2 X.q (fun ω => meanGiven X.q rest (a ∘ observe) (rest ω)) ≤
      P * (sigma ε link T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := by
    simpa only [predictedL2, ha] using hPa
  have hPb' : weightedL2 X.q (fun ω => meanGiven X.q observe (b ∘ rest) (observe ω)) ≤
      P * (sigma ε link T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := by
    simpa only [predictedL2, hb] using hPb
  have hPl' : weightedL2 X.q (fun ω => meanGiven X.q observe (f ∘ rest) (observe ω)) ≤
      P * (sigma ε link T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := by
    simpa only [predictedL2, hf] using hPl
  have h := gaussian_cross_le X.q X.hq.1 observe rest a b f hA hB hL (X.P i) (X.Z i)
    (thresholdAt_psd T (X.hC i)) (thresholdAt_projector T (X.hC i)).2
    hCE hK hKcap hTK hBcov X.reg.links.t_pos ht1 X.reg.contact hg1 hs X.reg.sigma_pos rfl
    (X.D_nonneg i) (cross_B₀_nonneg X i) hP (by norm_num : (0 : ℝ) ≤ 2) hTail hPa' hPb' hPl'
  dsimp only at h
  have hb_apply (ω : X.Atom) : b (rest ω) = X.B i ω := congrFun hb ω
  have hf_apply (ω : X.Atom) : f (rest ω) = X.L i ω := congrFun hf ω
  simp only [ha, hb, hf, hb_apply, hf_apply] at h
  have hconst : 6 * P * (4 + (544 + 16 * (2 : ℝ))) = 3480 * P := by ring
  rw [hconst] at h
  exact h

/-- The direct receiver uses only the first Gaussian reference term. -/
theorem cross_output {K : ℝ} (h : X.Cross K) (i : V) :
    |crossAverage X.q (X.A i)
        (fun ω => ((1 + X.C i + X.S₂ i)⁻¹).toEuclideanLin (X.B i ω))| ≤ K * ε * X.Fstar i := by
  have hh := h i 1 (by norm_num)
  dsimp only at hh
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hh)

end Networks.Heat.Experiment
