import Networks.RangeHeatExperiment
import Networks.HeatReplaceLowMoment
import Networks.HeatReplacePair

/-! Spectral decomposition of the linear score pairing in the actual coupling. -/

noncomputable section
namespace Networks.HeatReplace
open MeasureTheory ProbabilityTheory Letters Letters.Channel Matrix Heat HeatFlow
open HeatPosterior Posterior CoreScore Lupin LupinDiscrete
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Classical

variable {n : ℕ} {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype A] {μ : Measure S}

local notation "E" => Space n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem integral_linear_split (p : A → ℝ) (H : A → Mat) (J : Mat)
    (hM : ∀ a, (H a - J).IsHermitian) (hmean : ∑ a, p a • (H a - J) = 0)
    (h : ℝ) {a : S → A} {G D : S → E} (ha : Measurable a) (hG : Measurable G)
    (hG₂ : MemLp G 2 μ) (hD : MemLp D 2 μ) :
    (∫ x, ⟪D x, (H (a x)).toEuclideanLin (G x)⟫ ∂μ) =
      (∫ x, ⟪D x, J.toEuclideanLin (G x)⟫ ∂μ) +
      (∫ x, ⟪D x, (highPart h (hM (a x)) - ∑ b, p b • highPart h (hM b)).toEuclideanLin
        (G x)⟫ ∂μ) +
      (∫ x, ⟪D x, (centeredLow p h hM (a x)).toEuclideanLin (G x)⟫ ∂μ) := by
  let R (b : A) := highPart h (hM b) - ∑ c, p c • highPart h (hM c)
  let L := centeredLow p h hM
  have he (b : A) : H b = J + R b + L b := by
    unfold R L
    rw [centeredLow_eq_add_mean_high hM hmean]
    abel
  have hi (B : A → Mat) : Integrable (fun x => ⟪D x, (B (a x)).toEuclideanLin (G x)⟫) μ :=
    inner_integrable hD (memLp_finiteMatrix_apply B ha hG hG₂
      (k := ∑ b, ‖B b‖) (fun b => Finset.single_le_sum (fun _ _ => norm_nonneg _)
        (Finset.mem_univ b)))
  have hj := hi (fun _ => J)
  have hsum := integral_add (hj.add (hi R)) (hi L)
  simp only [Pi.add_apply] at hsum
  rw [← integral_add hj (hi R), ← hsum]
  apply integral_congr_ae
  filter_upwards with x
  rw [he, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_right,
    inner_add_right]

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (i : V)

local notation "Aᵢ" => Alphabet X.S (i,false)
local notation "observe" => (fun ω : X.Atom => ω (i,false))
local notation "pᵢ" => marginal observe X.q
local notation "noise" => replacementNoise (physicalR l) (physicalT l) (X.Z i)

set_option maxHeartbeats 1500000 in
theorem experiment_linear_split (u : ℝ) (hH : (noise u).PosDef)
    (hM : ∀ b : Aᵢ, (meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) b) -
      fisher X.q (X.A i) (noise u)).IsHermitian)
    (h : ℝ) {a : S → Aᵢ} {G D : S → E} (ha : Measurable a) (hG : Measurable G)
    (hG₂ : MemLp G 2 μ) (hD : MemLp D 2 μ) :
    (∫ x, ⟪D x, (meanScoreDerivative X.q (X.A i) (noise u)
      (X.emit (i,false) (a x))).toEuclideanLin (G x)⟫ ∂μ) =
      (∫ x, ⟪D x, (fisher X.q (X.A i) (noise u)).toEuclideanLin (G x)⟫ ∂μ) +
      (∫ x, ⟪D x, (highPart h (hM (a x)) - ∑ b, pᵢ b • highPart h (hM b)).toEuclideanLin
        (G x)⟫ ∂μ) +
      (∫ x, ⟪D x, (centeredLow pᵢ h hM (a x)).toEuclideanLin (G x)⟫ ∂μ) :=
  integral_linear_split pᵢ _ _ hM
    (marginal_centered_score_sum (X.A i) hH X.hq.1 X.hq.2 observe (X.emit (i,false))
      (fun _ => rfl)) h ha hG hG₂ hD

namespace Pair

variable {X i} {C : ℝ} (P : Pair X i C)

set_option maxHeartbeats 1500000 in
theorem linear_split (u : ℝ) (hH : (noise u).PosDef)
    (hM : ∀ b : Aᵢ, (meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) b) -
      fisher X.q (X.A i) (noise u)).IsHermitian) (h : ℝ) :
    let D : PairSpace X → E := fun z => weakDraw X i z.1 - z.2
    let a : PairSpace X → Aᵢ := fun z => z.1.1 (i,false)
    (∫ z, ⟪D z, (meanScoreDerivative X.q (X.A i) (noise u)
      (X.emit (i,false) (a z))).toEuclideanLin z.2⟫ ∂P.η) =
      (∫ z, ⟪D z, (fisher X.q (X.A i) (noise u)).toEuclideanLin z.2⟫ ∂P.η) +
      (∫ z, ⟪D z, (highPart h (hM (a z)) - ∑ b, pᵢ b • highPart h (hM b)).toEuclideanLin
        z.2⟫ ∂P.η) +
      (∫ z, ⟪D z, (centeredLow pᵢ h hM (a z)).toEuclideanLin z.2⟫ ∂P.η) := by
  intro D a
  have ha : Measurable a :=
    (measurable_of_finite observe).comp (measurable_fst.comp measurable_fst)
  have hD : Measurable D := ((measurable_weakDraw X i).comp measurable_fst).sub measurable_snd
  have hD₂ : MemLp D 2 P.η :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mpr P.modifiedCost.1
  have hG : MemLp (id : E → E) 2 (P.η.map Prod.snd) := by
    rw [P.reference_marginal]
    exact IsGaussian.memLp_two_id
  have hG₂ : MemLp Prod.snd 2 P.η := hG.comp_of_map measurable_snd.aemeasurable
  exact experiment_linear_split X i u hH hM h ha measurable_snd hG₂ hD₂

end Pair
end Networks.HeatReplace

#print axioms Networks.HeatReplace.Pair.linear_split

