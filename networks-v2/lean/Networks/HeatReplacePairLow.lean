import Networks.HeatReplacePair
import Networks.HeatReplacePairLowSupport
import Networks.HeatReplaceLowMomentExperiment

/-! The centered low spectral pairing on the original Gaussian transport. -/

noncomputable section

namespace Networks.HeatReplace.Pair

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow Heat.Resample Lupin LupinDiscrete CoreScore
open scoped ENNReal InnerProductSpace MatrixOrder Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable {X : Experiment V n Δ ε l T} {i : V} {C : ℝ}

local notation "Eₙ" => Space n
local notation "Aᵢ" => Alphabet X.S (i, false)
local notation "obs" => (fun ω : X.Atom => ω (i, false))
local notation "weight" => Posterior.marginal obs X.q

set_option maxHeartbeats 1500000 in
/-- Conditionally resample the A label to estimate its centered low pairing.
Both the original displacement and the original Gaussian are retained. -/
theorem low_resampled_le (P : Pair X i C) (hC : 0 ≤ C)
    (M : Aᵢ → CovMatrix n) (hM : ∀ b, (M b).IsHermitian) (j : ℝ)
    (hj : 0 ≤ j) (henergy : (∑ b, weight b * froSq (M b)) ≤ 2 * j) :
    let m := ⌈1 / ε⌉₊
    let a := physicalT l / ε
    let h := 1 + Real.sqrt (j / X.Fstar i)
    let Mc := centeredLow weight h hM
    |∫ z, ⟪weakDraw X i z.1 - z.1.2.2, (Mc (z.1.1 (i, false))).toEuclideanLin z.1.2.2⟫_ℝ ∂P.η| ≤
      Real.sqrt (384 * C) * (Real.sqrt (ε * X.Fstar i) *
        Real.sqrt (a * ε * j + h ^ 2 * a * ((m : ℝ) * X.D i))) := by
  intro m a h Mc
  let δ : X.Rest i → (Eₙ × Eₙ) → Eₙ := fun r u =>
    Real.sqrt (physicalT l) • X.restInterference i r + u.1 - u.2
  let g : Eₙ × Eₙ → Eₙ := Prod.snd
  let μ := wordNoiseLaw X.q (X.rest i) P.ν
  let : ∀ z, IsProbabilityMeasure (P.ν z) := P.prob
  have hm : 0 < m ∧ 1 / ε ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 / ε :=
    copyCount_bounds X.reg.eps_pos X.reg.eps_one
  have hδeq (y : FirstSpace X) : δ (X.rest i y.1) y.2 = weakDraw X i y - y.2.2 := by
    unfold δ weakDraw
    rw [X.L_eq_restInterference]
    rfl
  have hδ : Measurable (fun z : X.Rest i × (Eₙ × Eₙ) => δ z.1 z.2) := by
    unfold δ
    have hr : Measurable (X.restInterference i) := measurable_of_finite _
    fun_prop
  have hg : Measurable g := measurable_snd
  have hrest : Measurable (X.rest i) := measurable_of_finite _
  have hL : Measurable (fun y : FirstSpace X => weakDraw X i y - y.2.2) :=
    (measurable_weakDraw X i).sub (measurable_snd.comp measurable_snd)
  have hδ₂ : MemLp (fun y : FirstSpace X => δ (X.rest i y.1) y.2) 2 μ := by
    simp_rw [hδeq]
    exact (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mpr P.dist
  have hδcost : secondMoment μ (fun y : FirstSpace X => δ (X.rest i y.1) y.2) ≤
      (12 * C) * (ε * X.Fstar i) := by
    simp_rw [hδeq]
    exact P.cost.trans_eq (mul_assoc _ _ _)
  obtain ⟨hR, hRcap, _⟩ := padding_bounds X i (u := 0) le_rfl
  have ha : 0 ≤ a := (split_variance_bounds X.reg).1.le
  have hh : 0 ≤ h := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hb := X.low_copy_bilinear_le i P.ν (m := m) (g := g) (δ := δ) (M := M)
    (R := smallCov X i) (a := a) (j := j) (h := h) (Cδ := 12 * C)
    hm.1 hm.2.1 hM hh hj henergy hg hR ha (Matrix.le_iff.mp hRcap) P.gaussian
    hδ hδ₂ (mul_nonneg (by norm_num) hC) hδcost
  have hG₂ : MemLp (fun y : FirstSpace X => g y.2) 2 μ :=
    IsGaussian.memLp_two_id.comp_measurePreserving
      (show MeasurePreserving (fun y : FirstSpace X => g y.2) μ
        (multivariateGaussian (0 : Eₙ) (smallCov X i)) from ⟨hg.comp measurable_snd, P.gaussian⟩)
  have he := integral_copyNoiseLaw_inner_of_global (δ := δ) (G := g) hm.1 X.q X.hq.1 obs
    (X.rest i) hrest P.ν Mc hδ hg hδ₂ hG₂
  let f : FirstSpace X → ℝ := fun y => ⟪weakDraw X i y - y.2.2, (Mc (obs y.1)).toEuclideanLin y.2.2⟫_ℝ
  have hfl : Measurable (fun y : FirstSpace X => obs y.1) := (measurable_of_finite obs).comp measurable_fst
  have hfs : Measurable (fun y : FirstSpace X => y.2.2) := measurable_snd.comp measurable_snd
  have hf : Measurable f := hL.inner (measurable_projected Mc hfl hfs)
  have hF := integral_map (μ := P.η) measurable_fst.aemeasurable hf.aestronglyMeasurable
  rw [P.left] at hF
  simp_rw [hδeq] at he
  have e := he.trans hF
  dsimp only at hb
  rw [show (32 : ℝ) * (12 * C) = 384 * C by ring] at hb
  exact (congrArg (fun z : ℝ => |z|) e.symm).trans_le hb
end Networks.HeatReplace.Pair
