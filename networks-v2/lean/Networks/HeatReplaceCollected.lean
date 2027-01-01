import Networks.HeatReplaceAggregate
import Networks.HeatReplacePairConstant
import Networks.HeatReplaceMean
import Networks.RangeHeatSplit

/-! The three contributions of the smoothed score. We keep the linear
coefficient separate so its high and low spectral parts can use different
couplings. -/

noncomputable section

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin Set Posterior
open scoped RealInnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ} (P : Pair X i C)

local notation "A₀" => Alphabet X.S (i,false)
local notation "noise" => replacementNoise (physicalR l) (physicalT l) (X.Z i)
local notation "weight" => marginal (fun ω : X.Atom => ω (i,false)) X.q

def contribution (N : A₀ → CovMatrix n) : ℝ :=
  ∫ z, ⟪weakDraw X i z.1 - z.2, (N (z.1.1 (i,false))).toEuclideanLin z.2⟫ ∂P.η

def originalContribution (N : A₀ → CovMatrix n) : ℝ :=
  ∫ z, ⟪weakDraw X i z.1 - z.1.2.2, (N (z.1.1 (i,false))).toEuclideanLin z.1.2.2⟫ ∂P.η

def constantContribution {u : ℝ} (hΩ : (noise u).PosDef) : ℝ :=
  let B := ((physicalR l + u) • 1 + X.C i + physicalT l • X.Z i)⁻¹
  ∫ z, ⟪weakDraw X i z.1 - z.2,
    B.toEuclideanLin (X.A i z.1.1) + scoreMean X.q (X.A i) hΩ B (X.A i z.1.1)⟫ ∂P.η

def scoreContribution (u : ℝ) : ℝ :=
  ∫ z, scorePairing X.q (X.A i) (noise u) z ∂P.padded u

theorem mean_contribution_le {u : ℝ} (hu : 0 ≤ u) :
    P.contribution (fun _ => fisher X.q (X.A i) (noise u)) ≤ 2 * (ε * X.Fstar i) := by
  obtain ⟨hJ,hJ'⟩ := replacement_fisher_bounds X i hu
  exact replacement_mean_linear_le_budget X i (split_variance_bounds X.reg).1
    P.η ((measurable_weakDraw X i).comp measurable_fst) measurable_snd P.draw_law
    P.reference_marginal hJ hJ'

/-- The current and original couplings appear with opposite signs in the
change term. Resampling is only used after returning to the original law. -/
theorem split_contribution {u : ℝ} (hΩ : (noise u).PosDef)
    (hM : ∀ a : A₀, (meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) a) -
      fisher X.q (X.A i) (noise u)).IsHermitian) (h : ℝ) :
    let high := fun a => highPart h (hM a) - ∑ b, weight b • highPart h (hM b)
    let low := centeredLow weight h hM
    P.contribution (fun a => meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) a)) =
      P.contribution (fun _ => fisher X.q (X.A i) (noise u)) + P.contribution high +
      (P.contribution low - P.originalContribution low) + P.originalContribution low := by
  intro high low
  rw [add_assoc (_ + _) (_ - _) _, sub_add_cancel]
  exact P.linear_split u hΩ hM h

/-- The three physical estimates used before the spectral split. -/
def ResidualBound (α β u : ℝ) (hΩ : (noise u).PosDef) : Prop :=
  ∃ z₂ : ℝ, P.scoreContribution u =
      P.constantContribution hΩ + z₂ +
      P.contribution (fun a => meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) a)) ∧
    z₂ ≤ (4 * (physicalT l / ε)) * Real.sqrt ((24 * C + 8) * (ε * X.Fstar i)) *
      Real.sqrt ((X.vertex i α β).j u)

set_option maxHeartbeats 600000 in
theorem pointwise_of_linear_parts (hC : 0 ≤ C) (α β u : ℝ)
    (hu : u ∈ Icc 0 ((1 / 100) * physicalT l)) (hΩ : (noise u).PosDef)
    (hres : P.ResidualBound α β u hΩ)
    (hM : ∀ a : A₀, (meanScoreDerivative X.q (X.A i) (noise u) (X.emit (i,false) a) -
      fisher X.q (X.A i) (noise u)).IsHermitian) :
    let j := (X.vertex i α β).j u
    let a := physicalT l / ε
    let F := X.Fstar i
    let D := X.D i
    let h := 1 + Real.sqrt (j / F)
    let m : ℝ := ⌈1 / ε⌉₊
    let high := fun a => highPart h (hM a) - ∑ b, weight b • highPart h (hM b)
    let low := centeredLow weight h hM
    P.contribution high ≤ (4 * Real.sqrt (72 * C + 60)) *
      (Real.sqrt (ε ^ 2 * F) * Real.sqrt (a * j)) →
    |P.contribution low - P.originalContribution low| ≤ (4 * (1 + Real.sqrt (12 * C))) *
      (Real.sqrt (a * D) * (Real.sqrt (a * j) + h * Real.sqrt (ε * F))) →
    |P.originalContribution low| ≤ Real.sqrt (384 * C) * (Real.sqrt (ε * F) *
      Real.sqrt (a * ε * j + h ^ 2 * a * (m * D))) →
    (X.vertex i α β).V u - (X.vertex i α β).U u ≤ (20 * pairingCost Δ C) *
      (ε * F + Real.sqrt (ε * physicalT l * F * j)) := by
  intro j a F D h m high low hhigh hchange hlow
  obtain ⟨z₂,hs,h₂⟩ := hres
  refine P.pointwise_of_six hC α β u hu (P.constantContribution hΩ) z₂
    (P.contribution (fun _ => fisher X.q (X.A i) (noise u))) (P.contribution high)
    (P.contribution low - P.originalContribution low) (P.originalContribution low)
    ?_ (P.constant_pairing_le α β u hu.1 hΩ) h₂ (P.mean_contribution_le hu.1)
    hhigh ((le_abs_self _).trans hchange) ((le_abs_self _).trans hlow)
  refine hs.trans ?_
  rw [P.split_contribution hΩ hM h]
  simp only [add_assoc, high, low]

end Networks.HeatReplace.Pair
