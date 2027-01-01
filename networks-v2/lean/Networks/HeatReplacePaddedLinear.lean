import Networks.HeatReplaceCollected
import Networks.HeatReplaceLowMoment
import Networks.HeatReplaceMehler

/-! Independent centered padding preserves the linear part of the score pairing. -/

noncomputable section

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C)

/-- Independent padding preserves scalar integrals of the original coordinates. -/
theorem integral_padding_fst (K : CovMatrix n) (f : PairSpace X → ℝ) :
    (∫ z, f z.1 ∂P.η.prod (multivariateGaussian (0 : Space n) K)) = ∫ z, f z ∂P.η := by
  rw [integral_fun_fst, probReal_univ, one_smul]

/-- Adding a centered independent Gaussian to the reference leaves its pairing
with the displacement and any label-dependent linear coefficient unchanged. -/
theorem padded_linear_contribution (K : CovMatrix n) (N : Alphabet X.S (i,false) → CovMatrix n) :
    (∫ z, ⟪weakDraw X i z.1.1 - z.1.2,
      (N (z.1.1.1 (i,false))).toEuclideanLin (z.1.2 + z.2)⟫
      ∂P.η.prod (multivariateGaussian (0 : Space n) K)) = P.contribution N := by
  let γ := multivariateGaussian (0 : Space n) K
  let D : PairSpace X → Space n := fun z => weakDraw X i z.1 - z.2
  let a : PairSpace X → Alphabet X.S (i,false) := fun z => z.1.1 (i,false)
  have hDₘ : Measurable D := ((measurable_weakDraw X i).comp measurable_fst).sub measurable_snd
  have hD : MemLp D 2 P.η := (memLp_two_iff_integrable_sq_norm hDₘ.aestronglyMeasurable).2
    P.modifiedCost.1
  have hG : MemLp (Prod.snd : PairSpace X → Space n) 2 P.η :=
    IsGaussian.memLp_two_id.comp_measurePreserving ⟨measurable_snd, P.reference_marginal⟩
  have hZ : MemLp (id : Space n → Space n) 2 γ := IsGaussian.memLp_two_id
  have ha : Measurable a := (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
  classical
  have hN (b : Alphabet X.S (i,false)) : ‖N b‖ ≤ ∑ c, ‖N c‖ :=
    Finset.single_le_sum (fun c _ => norm_nonneg (N c)) (Finset.mem_univ b)
  have hNG : MemLp (fun z => (N (a z)).toEuclideanLin z.2) 2 P.η :=
    memLp_finiteMatrix_apply N ha measurable_snd hG hN
  have hNZ : MemLp (fun z : PairSpace X × Space n => (N (a z.1)).toEuclideanLin z.2) 2
      (P.η.prod γ) :=
    memLp_finiteMatrix_apply N (ha.comp measurable_fst) measurable_snd (hZ.comp_snd P.η) hN
  have hIG := (inner_integrable hD hNG).comp_fst (ν := γ)
  have hIZ := inner_integrable (hD.comp_fst γ) hNZ
  have hcenter : (∫ z : PairSpace X × Space n, ⟪D z.1, (N (a z.1)).toEuclideanLin z.2⟫
      ∂P.η.prod γ) = 0 := by
    rw [integral_prod _ hIZ]
    apply integral_eq_zero_of_ae
    filter_upwards [] with z
    let L := (innerSL ℝ (D z)).comp (N (a z)).toEuclideanLin.toContinuousLinearMap
    change (∫ w, L w ∂γ) = 0
    have hmean : (∫ w, w ∂γ) = 0 := integral_id_multivariateGaussian
    simpa only [id_eq, hmean, map_zero] using L.integral_comp_comm (hZ.integrable (by norm_num))
  change (∫ z : PairSpace X × Space n, ⟪D z.1, (N (a z.1)).toEuclideanLin (z.1.2 + z.2)⟫
    ∂P.η.prod γ) = P.contribution N
  simp only [map_add, inner_add_right]
  rw [integral_add hIG hIZ, hcenter, add_zero]
  exact P.integral_padding_fst K (fun z => ⟪D z, (N (a z)).toEuclideanLin z.2⟫)

end Networks.HeatReplace.Pair
