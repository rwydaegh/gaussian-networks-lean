import Networks.HeatPredictExperiment

/-! Simultaneous prediction estimates on a receiver neighborhood. -/

noncomputable section

open scoped Classical BigOperators
open Networks.CoreScore Networks.Lupin Letters.Channel Networks.HeatPosterior Networks.LupinDiscrete

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V]
variable {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

private theorem pair_budget_le {i j : V} (hj : j ∈ neighborhood X.E i) :
    X.d j + X.w j ≤ X.B₀ i := by
  have ht := X.reg.links.t_pos.le
  have he := X.e_nonneg j
  change X.d j + X.w j ≤ ∑ k ∈ neighborhood X.E i, (X.d k + physicalT l * X.e k + X.w k)
  calc
    _ ≤ X.d j + physicalT l * X.e j + X.w j := by linarith only [mul_nonneg ht he]
    _ ≤ _ := Finset.single_le_sum (fun k _ =>
      add_nonneg (add_nonneg (X.d_nonneg k) (mul_nonneg ht (X.e_nonneg k)))
        (spectralExcess_nonneg (1 / 10) ((X.hC k).add (X.hS k)))) hj

private theorem pair_prediction_budget {i j : V} (hj : j ∈ neighborhood X.E i) :
    X.wordPrediction i (j,false) + X.wordPrediction i (j,true) ≤
      12 * (sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := by
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (X.pair_budget_le hj)) X.reg.sigma_pos.le
  exact (X.predictedL2_pair hj).trans (mul_le_mul_of_nonneg_left
    (add_le_add h (le_refl (Real.sqrt (X.D i)))) (by norm_num))

set_option maxHeartbeats 900000 in
/-- The three estimates in (heat-predict) hold together, with a constant
that depends only on the maximum degree. -/
theorem predictedL2_neighborhood (i : V) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    predictedL2 X.q (X.otherWords i (i,false)) (X.A i) +
      predictedL2 X.q g (X.B i) + predictedL2 X.q g (X.L i) ≤
      (12 * ((Δ : ℝ) + 2)) * (sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i)) := by
  intro g
  let M := 12 * (sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i))
  have hM : 0 ≤ M := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg X.reg.sigma_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hii : i ∈ neighborhood X.E i := by simp [neighborhood]
  have hiA : (i,false) ∈ senders X.E i := by simp [senders, hii]
  have hpair := X.pair_prediction_budget hii
  have hB : predictedL2 X.q g (X.B i) ≤ X.wordPrediction i (i,true) :=
    X.wordPrediction_coordinate_le hiA (by simp)
  have hAB : predictedL2 X.q (X.otherWords i (i,false)) (X.A i) +
      predictedL2 X.q g (X.B i) ≤ M := by
    calc
      _ ≤ X.wordPrediction i (i,false) + X.wordPrediction i (i,true) :=
        add_le_add (le_refl _) hB
      _ ≤ M := hpair
  have hB' : predictedL2 X.q g (X.B i) ≤ M := by
    have hne := predictedL2_nonneg X.q (X.otherWords i (i,false)) (X.A i)
    linarith only [hAB, hne]
  have hg (j : V) (hj : j ∈ incoming X.E i) : predictedL2 X.q g (X.A j) ≤ M := by
    have hne : (i,false) ≠ (j,false) := by
      intro h
      have he : i = j := congrArg Prod.fst h
      subst j
      exact X.hE.loopless i (mem_incoming.mp hj)
    have hj' : j ∈ neighborhood X.E i := Finset.mem_insert_of_mem hj
    have h₁ : predictedL2 X.q g (X.A j) ≤ X.wordPrediction i (j,false) :=
      X.wordPrediction_coordinate_le hiA hne
    have h₂ := X.pair_prediction_budget hj'
    have h₃ : 0 ≤ X.wordPrediction i (j,true) := predictedL2_nonneg _ _ _
    linarith only [h₁, h₂, h₃]
  let c := Real.sqrt (physicalXi l)
  have hc : |c| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using X.reg.xi_eps.trans X.reg.eps_one⟩
  let I := incoming X.E i
  have hsum : predictedL2 X.q g (fun ω => ∑ j ∈ I, c • X.A j ω) ≤ (Δ : ℝ) * M := by
    calc
      _ ≤ ∑ j ∈ I, |c| * predictedL2 X.q g (X.A j) :=
        predictedL2_weighted_sum_le X.hq.1 g I (fun _ => c) X.A
      _ ≤ ∑ _j ∈ I, M := by
        apply Finset.sum_le_sum
        intro j hj
        exact (mul_le_mul_of_nonneg_left (hg j hj) (abs_nonneg _)).trans
          (mul_le_of_le_one_left hM hc)
      _ = (I.card : ℝ) * M := by simp
      _ ≤ (Δ : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast X.hE.indegree i) hM
  have hL : predictedL2 X.q g (X.L i) ≤ M + (Δ : ℝ) * M := by
    change predictedL2 X.q g (fun ω => X.B i ω + ∑ j ∈ I, c • X.A j ω) ≤ _
    refine (predictedL2_add X.hq.1 g (X.B i) (fun ω => ∑ j ∈ I, c • X.A j ω)).trans ?_
    exact add_le_add hB' hsum
  calc
    _ ≤ M + (M + (Δ : ℝ) * M) := add_le_add hAB hL
    _ = _ := by dsimp [M]; ring

/-- Each of the three predicted norms is bounded by the neighborhood budget. -/
theorem predictedL2_neighborhood_each (i : V) :
    let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
    let M := (12 * ((Δ : ℝ) + 2)) * (sigma ε l T * Real.sqrt (X.B₀ i) + Real.sqrt (X.D i))
    predictedL2 X.q (X.otherWords i (i,false)) (X.A i) ≤ M ∧
      predictedL2 X.q g (X.B i) ≤ M ∧ predictedL2 X.q g (X.L i) ≤ M := by
  intro g M
  have H := X.predictedL2_neighborhood i
  have hA := predictedL2_nonneg X.q (X.otherWords i (i,false)) (X.A i)
  have hB := predictedL2_nonneg X.q g (X.B i)
  have hL := predictedL2_nonneg X.q g (X.L i)
  change predictedL2 X.q (X.otherWords i (i,false)) (X.A i) +
    predictedL2 X.q g (X.B i) + predictedL2 X.q g (X.L i) ≤ M at H
  exact ⟨by linarith only [H, hB, hL], by linarith only [H, hA, hL], by linarith only [H, hA, hB]⟩

end Networks.Heat.Experiment
