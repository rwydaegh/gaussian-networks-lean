import Networks.HeatFlowPaths
import Networks.HeatFlowContinuity
import Networks.HeatFlowSegment

/-! Continuity and nonnegativity of the relative Fisher information on the
physical replacement path. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

theorem replacementNoise_isHermitian {r t : ℝ} {Z : CovMatrix n}
    (hZ : Z.IsHermitian) (v : ℝ) : (replacementNoise r t Z v).IsHermitian := by
  unfold replacementNoise
  exact (isHermitian_one.smul (by simp [IsSelfAdjoint])).add
    (hZ.smul (by simp [IsSelfAdjoint]))

theorem localVertex_j_continuousAt {p : Ω → ℝ} (A B L : Ω → Space n)
    (r t α β : ℝ) {Z : CovMatrix n} (w u : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (hZ : Z.IsHermitian) (hH : (replacementNoise r t Z u).PosDef) :
    ContinuousAt (localVertex p A B L r t α β Z w).j u := by
  let K (v : ℝ) : CovMatrix n := (r + v) • 1 + covariance p A + t • Z
  have hK : (K u).PosDef := by
    simpa only [K, replacementNoise, add_assoc, add_comm (covariance p A)] using
      reference_posDef p A hp hH
  have hdK : HasDerivAt K 1 u :=
    hasDerivAt_matrix_add_const
      (hasDerivAt_matrix_add_const (hasDerivAt_unitNoise r u) (covariance p A)) (t • Z)
  exact continuousAt_relativeFisher_path A hp hp1
    (hasDerivAt_replacementNoise r t Z u) hH
    (Filter.Eventually.of_forall (replacementNoise_isHermitian hZ)) hdK hK

theorem localVertex_j_nonneg {p : Ω → ℝ} (A B L : Ω → Space n)
    (r t α β : ℝ) {Z : CovMatrix n} (w u : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0)
    (hH : (replacementNoise r t Z u).PosDef) :
    0 ≤ (localVertex p A B L r t α β Z w).j u := by
  have h := matching_fisher_posSemidef A hp hp1 hA hH
  exact h.trace_nonneg.trans_eq (by
    simp only [localVertex, relativeFisher, replacementNoise, add_assoc, add_comm (covariance p A)])

theorem localVertex_paths {p : Ω → ℝ} (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) (hw : 0 ≤ w)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hA : mean p A = 0)
    (hZ : Z.IsHermitian)
    (hH : ∀ u ∈ Icc 0 ((1 / 100) * t), (replacementNoise r t Z u).PosDef)
    (hN : ∀ x ∈ Icc 0 1, (segmentNoise r t Z x).PosDef)
    (hU : ∀ u ∈ Icc 0 ((1 / 100) * t),
      HasDerivAt (fun v => h0 (mixtureDensity p A (replacementNoise r t Z v)))
        (fisher p A (replacementNoise r t Z u)).trace u)
    (hV : ∀ u ∈ Icc 0 ((1 / 100) * t),
      HasDerivAt (fun v => h0 (mixtureDensity p
        (fun ω => A ω + Real.sqrt t • L ω) ((r + v) • 1)))
        (fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace u)
    (hP : ∀ x ∈ Icc 0 1, HasDerivAt
      (fun v => h0 (mixtureDensity p A (segmentNoise r t Z v)))
      (fisher p A (segmentNoise r t Z x) * (replacementNoise r t Z ((1 / 100) * t) - 1)).trace x) :
    LupinHeat.Paths (localVertex p A B L r t α β Z w) (1 / 100) t := by
  apply localVertex_paths_of_derivatives p A B L r t α β Z w hw
  · intro u hu
    exact (localVertex_j_continuousAt A B L r t α β w u hp hp1 hZ (hH u hu)).continuousWithinAt
  · intro u hu
    exact localVertex_j_nonneg A B L r t α β w u hp hp1 hA (hH u hu)
  · intro u hu
    exact hasDerivAt_localVertex_U p A B L r t α β Z w u hp (hH u hu) (hU u hu)
  · intro u hu
    exact (hasDerivAt_localVertex_V p A B L r t α β Z w u hp (hH u hu) (hV u hu)).differentiableAt
  · intro x hx
    exact (hasDerivAt_localVertex_P p A B L r t α β Z w x hp (hN x hx) (hP x hx)).differentiableAt

end Networks.HeatFlow
