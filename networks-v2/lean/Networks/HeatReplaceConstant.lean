import Networks.HeatCrossExperiment
import Networks.HeatNoise
import Networks.HeatReplaceArithmetic

/-! The constant part of the Gaussian score expansion in the replacement step. -/

noncomputable section

open scoped BigOperators InnerProductSpace Classical

namespace Networks.HeatReplace

open Heat HeatPosterior HeatFlow Posterior Letters.Channel Matrix CoreScore Lupin LupinDiscrete

variable {Ω U : Type*} [Fintype Ω] [Fintype U] {n : ℕ}

theorem marginal_power (p : Ω → ℝ) (g : Ω → U) (v : U → Space n) :
    power (marginal g p) v = power p (v ∘ g) :=
  marginal_sum_mul p g (fun a => ‖v a‖ ^ 2)

private theorem crossAverage_add_right (p : Ω → ℝ)
    (L v w : Ω → Space n) :
    crossAverage p L (fun x => v x + w x) = crossAverage p L v + crossAverage p L w := by
  simp only [crossAverage, inner_add_right, mul_add, Finset.sum_add_distrib]

/-- Pair the conditional mean of a scaled displacement with a vector that depends
only on the observed word. -/
theorem constant_pair_eq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → U) (L : Ω → Space n) (v : U → Space n) (r : ℝ) :
    (∑ a, marginal g p a * ⟪r • meanGiven p g L a, v a⟫_ℝ) =
      r * crossAverage p L (v ∘ g) := by
  rw [crossAverage_meanGiven_left p hp g L v]
  unfold crossAverage
  rw [marginal_sum_mul p g (fun a => ⟪r • meanGiven p g L a, v a⟫_ℝ), Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by
    simp only [Function.comp_apply, real_inner_smul_left]
    ring

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

private theorem sqrt_deficit_le (i : V) :
    Real.sqrt (X.D i) ≤ sigma ε l T * Real.sqrt (X.Fstar i) := by
  have hs := X.reg.sigma_pos
  have h : X.D i ≤ sigma ε l T ^ 2 * X.Fstar i := by
    rw [Experiment.Fstar, mul_add, mul_div_cancel₀ _ (pow_pos hs 2).ne']
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (X.F_nonneg i))
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]

/-- The conditional mean of the interfering word has a small weighted norm
at the original finite sender labels. -/
theorem constant_prediction_bound (hp : X.CrossPredictions (12 * ((Δ : ℝ) + 2))) (i : V) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    predictedL2 X.q g (X.L i) ≤
      (24 * ((Δ : ℝ) + 2)) * Real.sqrt (ε * X.Fstar i) := by
  intro g
  let S := Real.sqrt (X.Fstar i)
  have he := X.reg.eps_pos.le
  have hs := X.reg.sigma_pos.le
  have h := (hp i).2.2
  have hb : Real.sqrt (X.B₀ i) ≤ S :=
    Real.sqrt_le_sqrt ((X.B₀_le_F i).trans (X.F_le_Fstar i))
  have hs' : sigma ε l T ≤ Real.sqrt ε := X.reg.sigma_eps.trans
    (Real.le_sqrt_of_sq_le X.reg.eps_sq)
  have hsum : sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i) ≤
      2 * (Real.sqrt ε * S) := by
    calc
      _ ≤ sigma ε l T * S + sigma ε l T * S :=
        add_le_add (mul_le_mul_of_nonneg_left hb hs) (sqrt_deficit_le X i)
      _ ≤ Real.sqrt ε * S + Real.sqrt ε * S :=
        add_le_add (mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hs' (Real.sqrt_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ (12 * ((Δ : ℝ) + 2)) * (sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := h
    _ ≤ (12 * ((Δ : ℝ) + 2)) * (2 * (Real.sqrt ε * S)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [Real.sqrt_mul he]; dsimp [S]; ring

set_option maxHeartbeats 1500000 in
/-- The constant score pairing for the replacement experiment. The vector
`c` is the conditional mean of the relative score, with energy at most `j`. -/
theorem constant_pair_bound_of_cross (hp : X.CrossPredictions (12 * ((Δ : ℝ) + 2)))
    (hcross : X.Cross (41760 * ((Δ : ℝ) + 2))) (i : V) {s j : ℝ} (hs : 1 / 2 ≤ s)
    (c : Alphabet X.S (i,false) → Space n)
    (hc : power (marginal (fun ω : X.Atom => ω (i,false)) X.q) c ≤ j) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    let P := (s • 1 + X.C i + physicalT l • X.Z i)⁻¹
    |∑ a, marginal g X.q a * ⟪Real.sqrt (physicalT l) • meanGiven X.q g (X.L i) a,
      P.toEuclideanLin (X.emit (i,false) a) + c a⟫_ℝ| ≤
      (41760 * ((Δ : ℝ) + 2)) *
        (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * j)) := by
  intro g P
  let t := physicalT l
  let K := 41760 * ((Δ : ℝ) + 2)
  let K' := 24 * ((Δ : ℝ) + 2)
  let A := X.A i
  let L := X.L i
  let v : Alphabet X.S (i,false) → Space n := fun a => P.toEuclideanLin (X.emit (i,false) a)
  have ht := X.reg.links.t_pos.le
  have hε := X.reg.eps_pos.le
  have hF := X.Fstar_nonneg i
  have hK : 0 ≤ K := by positivity
  have hK' : K' ≤ K := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hP : P.IsHermitian := by
    have hZ : (X.Z i).PosSemidef := spectralCap_posSemidef (by norm_num) (X.hH i)
    have hM : (s • (1 : CovMatrix n) + X.C i + t • X.Z i).PosSemidef :=
      ((PosSemidef.one.smul (by linarith only [hs])).add (X.hC i)).add (hZ.smul ht)
    exact hM.isHermitian.inv
  have hlin : |crossAverage X.q L (v ∘ g)| ≤ K * ε * X.Fstar i := by
    have hadd := hcross i s hs
    have hr : crossAverage X.q L (v ∘ g) =
        crossAverage X.q A (fun ω => P.toEuclideanLin (L ω)) := by
      unfold crossAverage
      apply Finset.sum_congr rfl
      intro ω _
      congr 1
      change ⟪L ω, P.toEuclideanLin (A ω)⟫_ℝ = ⟪A ω, P.toEuclideanLin (L ω)⟫_ℝ
      calc
        _ = ⟪P.toEuclideanLin (A ω), L ω⟫_ℝ := real_inner_comm _ _
        _ = _ := inner_toEuclideanLin_left hP _ _
    rw [hr]
    change |crossAverage X.q A (fun ω => ((1 + X.C i + X.S₂ i)⁻¹).toEuclideanLin (X.B i ω))| +
      |crossAverage X.q A (fun ω => P.toEuclideanLin (L ω))| +
      |crossAverage X.q A (fun ω => (P ^ 2).toEuclideanLin (L ω))| ≤ K * ε * X.Fstar i at hadd
    linarith only [hadd, abs_nonneg (crossAverage X.q A
      (fun ω => ((1 + X.C i + X.S₂ i)⁻¹).toEuclideanLin (X.B i ω))),
      abs_nonneg (crossAverage X.q A (fun ω => (P ^ 2).toEuclideanLin (L ω)))]
  have hc' : Real.sqrt (power X.q (c ∘ g)) ≤ Real.sqrt j :=
    Real.sqrt_le_sqrt ((marginal_power X.q g c).symm.trans_le hc)
  have hres : |crossAverage X.q L (c ∘ g)| ≤
      (K' * Real.sqrt (ε * X.Fstar i)) * Real.sqrt j := by
    rw [crossAverage_meanGiven_left X.q X.hq.1 g L c]
    exact (abs_crossAverage_le_sqrt_power X.q X.hq.1 _ _).trans
      (mul_le_mul (constant_prediction_bound X hp i) hc' (Real.sqrt_nonneg _) (by positivity))
  have ht' : Real.sqrt t ≤ 1 :=
    (Real.sqrt_le_sqrt (X.reg.t_small.trans (by norm_num : (1 / 1000000 : ℝ) ≤ 1))).trans_eq
      Real.sqrt_one
  change |∑ a, marginal g X.q a * ⟪Real.sqrt t • meanGiven X.q g L a, v a + c a⟫_ℝ| ≤ _
  rw [constant_pair_eq X.q X.hq.1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt t * |crossAverage X.q L (fun ω => (v ∘ g) ω + (c ∘ g) ω)| ≤ _
  rw [crossAverage_add_right]
  calc
    _ ≤ Real.sqrt t * (|crossAverage X.q L (v ∘ g)| + |crossAverage X.q L (c ∘ g)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le ..) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt t * (K * ε * X.Fstar i + (K' * Real.sqrt (ε * X.Fstar i)) * Real.sqrt j) :=
      mul_le_mul_of_nonneg_left (add_le_add hlin hres) (Real.sqrt_nonneg _)
    _ = Real.sqrt t * (K * ε * X.Fstar i) +
        K' * ((Real.sqrt t * Real.sqrt (ε * X.Fstar i)) * Real.sqrt j) := by ring
    _ ≤ K * ε * X.Fstar i + K * Real.sqrt (ε * t * X.Fstar i * j) := by
      rw [heatReplace_mixed_sqrt hε ht hF]
      exact add_le_add (mul_le_of_le_one_left (by positivity) ht')
        (mul_le_mul_of_nonneg_right hK' (Real.sqrt_nonneg _))
    _ = _ := by ring

end Networks.HeatReplace
