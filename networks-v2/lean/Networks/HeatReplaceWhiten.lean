import Networks.HeatReplacePadding
import Networks.HeatTransportKnothe

/-! Standardize the padded Gaussian and the final fresh Gaussian with the same
covariance square root. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open scoped MatrixOrder

variable {n : ℕ}

local notation "E" => Space n
local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

theorem measurePreserving_covariance_scale {H : Sq} (hH : H.PosDef)
    {b : ℝ} (hb : 0 ≤ b) :
    MeasurePreserving (fun z : E => Heat.covarianceSqrtEquiv hH (b • z))
      (stdGaussian E) (multivariateGaussian 0 (b ^ 2 • H)) := by
  refine ⟨(Heat.covarianceSqrtEquiv hH).continuous.measurable.comp (by fun_prop), ?_⟩
  have hs : CFC.sqrt (b ^ 2 • H) = b • CFC.sqrt H := by
    apply CFC.sqrt_unique _ ((CFC.sqrt_nonneg H).posSemidef.smul hb).nonneg
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
      CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  unfold multivariateGaussian
  simp only [hs, zero_add]
  apply congrArg (fun f : E → E => (stdGaussian E).map f)
  funext z
  rw [Heat.covarianceSqrtEquiv_apply, map_smul, map_smul, smul_apply]

theorem measurePreserving_standardize_covariance {H : Sq} (hH : H.PosDef)
    {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (fun y : E => b⁻¹ • (Heat.covarianceSqrtEquiv hH).symm y)
      (multivariateGaussian 0 (b ^ 2 • H)) (stdGaussian E) := by
  have hm : Measurable (fun y : E => b⁻¹ • (Heat.covarianceSqrtEquiv hH).symm y) :=
    by fun_prop
  have hk := measurePreserving_covariance_scale hH hb.le
  refine ⟨hm, ?_⟩
  rw [← hk.map_eq, Measure.map_map hm hk.measurable]
  have hid : (fun y : E => b⁻¹ • (Heat.covarianceSqrtEquiv hH).symm y) ∘
      (fun z => Heat.covarianceSqrtEquiv hH (b • z)) = id := by
    funext z
    change b⁻¹ • (Heat.covarianceSqrtEquiv hH).symm
      (Heat.covarianceSqrtEquiv hH (b • z)) = z
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  rw [hid, Measure.map_id]

/-- Add fresh noise to a Gaussian already independent of the label. -/
theorem map_prod_padded_gaussian {U A : Type*} [MeasurableSpace U] [MeasurableSpace A]
    (μ : Measure U) [IsFiniteMeasure μ] {a : U → A} {g : U → E} (ha : Measurable a) (hg : Measurable g)
    {G K : Measure E} [SFinite G] [SFinite K]
    (hprod : μ.map (fun x => (a x, g x)) = (μ.map a).prod G) :
    (μ.prod K).map (fun p => (a p.1, g p.1 + p.2)) = (μ.map a).prod (G ∗ K) := by
  let f : U → A × E := fun w => (a w, g w)
  have hf : Measurable f := ha.prodMk hg
  let c : (A × E) × E → A × E := fun w => (w.1.1, w.1.2 + w.2)
  have hc : Measurable c := by fun_prop
  let d : A × (E × E) → A × E := Prod.map id (fun z => z.1 + z.2)
  have hd : Measurable d := by fun_prop
  calc
    _ = ((μ.map f).prod K).map c := by
      have hm := Measure.map_prod_map μ K hf (measurable_id (α := E))
      rw [Measure.map_id] at hm
      rw [hm, Measure.map_map hc (hf.prodMap measurable_id)]
      rfl
    _ = ((μ.map a).prod (G.prod K)).map d := by
      rw [show μ.map f = (μ.map a).prod G from hprod, ← Measure.prodAssoc_prod,
        Measure.map_map hd MeasurableEquiv.prodAssoc.measurable]
      rfl
    _ = _ := by
      have hm := Measure.map_prod_map (μ.map a) (G.prod K) (measurable_id (α := A))
        (measurable_fst.add measurable_snd)
      rw [Measure.map_id] at hm
      exact hm.symm

end Networks.HeatReplace
