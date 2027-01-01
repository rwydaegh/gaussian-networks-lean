import Networks.HeatReplacePair
import Networks.HeatCrossLocal
import Networks.HeatReplaceConstantEnergy
import Networks.RangeHeatPairs

/-! The constant component of the score pairing on the physical replacement coupling. -/

noncomputable section

open scoped InnerProductSpace Classical

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Heat HeatFlow Letters.Channel Matrix CoreScore Lupin LupinDiscrete

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C)

private theorem label_fresh_noise :
    P.η.map (fun z => (z.1.1 (i,false), z.1.2.1)) =
      ((law X.q).map (fun ω : X.Atom => ω (i,false))).prod
        (multivariateGaussian 0 ((physicalT l / ε) • 1)) := by
  let g : X.Atom → Alphabet X.S (i,false) := fun ω => ω (i,false)
  have hg : Measurable g := measurable_of_finite _
  let f : PairSpace X → X.Atom × Space n := fun z => (z.1.1,z.1.2.1)
  have hf : Measurable f := by fun_prop
  calc
    _ = (P.η.map f).map (Prod.map g id) := by
      rw [Measure.map_map (hg.prodMap measurable_id) hf]
      rfl
    _ = _ := by
      change ((P.η.map (fun z => (z.1.1,z.1.2.1))).map (Prod.map g id)) = _
      rw [P.atom_noise, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id]

set_option maxHeartbeats 1500000 in
/-- The actual replacement constant term is bounded by the local error budget
and the Fisher excess, using the centered noise laws supplied by `Pair`. -/
theorem constant_pairing_le (α β u : ℝ) (hu : 0 ≤ u)
    (hΩ : (replacementNoise (physicalR l) (physicalT l) (X.Z i) u).PosDef) :
    let M := ((physicalR l + u) • 1 + X.C i + physicalT l • X.Z i)⁻¹
    (∫ z, ⟪weakDraw X i z.1 - z.2,
      M.toEuclideanLin (X.A i z.1.1) + scoreMean X.q (X.A i) hΩ M (X.A i z.1.1)⟫_ℝ ∂P.η)
      ≤ (41760 * ((Δ : ℝ) + 2)) *
        (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * (X.vertex i α β).j u)) := by
  have hp : X.CrossPredictions (12 * ((Δ : ℝ) + 2)) := fun i =>
    X.predictedL2_neighborhood_each i
  have h := integral_constant_score_le_of_cross X hp X.cross_bound i α β u hu hΩ
    (ω := fun z : PairSpace X => z.1.1) (measurable_fst.comp measurable_fst) P.atom_law
    (Z := fun z : PairSpace X => z.1.2.1) (G := Prod.snd)
    (measurable_fst.comp (measurable_snd.comp measurable_fst)) measurable_snd
    P.label_fresh_noise P.reference IsGaussian.integrable_id IsGaussian.integrable_id
    integral_id_multivariateGaussian integral_id_multivariateGaussian
  exact (le_abs_self _).trans h

end Networks.HeatReplace.Pair
