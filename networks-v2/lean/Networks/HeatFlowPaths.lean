import Networks.HeatVertex
import Networks.HeatFlowTime

/-! Derivatives and endpoint joins for the physical noise paths. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory Set
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

theorem hasDerivAt_matrix_add_const {N : ℝ → CovMatrix n} {B : CovMatrix n} {u : ℝ}
    (hN : HasDerivAt N B u) (C : CovMatrix n) :
    HasDerivAt (fun v => N v + C) B u := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun v => N v i j + C i j) (B i j) u
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j).add_const (C i j))

theorem hasDerivAt_unitNoise (r u : ℝ) :
    HasDerivAt (fun v => (r + v) • (1 : CovMatrix n)) 1 u := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun v => (r + v) * (1 : CovMatrix n) i j) ((1 : CovMatrix n) i j) u
  simpa only [one_mul, id_eq] using
    (((hasDerivAt_id u).const_add r).mul_const ((1 : CovMatrix n) i j))

theorem hasDerivAt_replacementNoise (r t : ℝ) (Z : CovMatrix n) (u : ℝ) :
    HasDerivAt (replacementNoise r t Z) 1 u :=
  hasDerivAt_matrix_add_const (hasDerivAt_unitNoise r u) (t • Z)

theorem hasDerivAt_segmentNoise (r t : ℝ) (Z : CovMatrix n) (x : ℝ) :
    HasDerivAt (segmentNoise r t Z) (replacementNoise r t Z ((1 / 100) * t) - 1) x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt
    (fun v => (1 : CovMatrix n) i j + v * (replacementNoise r t Z ((1 / 100) * t) - 1) i j)
    ((replacementNoise r t Z ((1 / 100) * t) - 1) i j) x
  simpa only [one_mul, id_eq] using
    (((hasDerivAt_id x).mul_const ((replacementNoise r t Z ((1 / 100) * t) - 1) i j)).const_add
      ((1 : CovMatrix n) i j))

theorem reference_posDef (p : Ω → ℝ) (X : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) {H : CovMatrix n} (hH : H.PosDef) :
    (H + covariance p X).PosDef :=
  hH.add_posSemidef (covariance_posSemidef p X hp)

theorem hasDerivAt_localVertex_U (p : Ω → ℝ) (A B L : Ω → Space n) (r t α β : ℝ)
    (Z : CovMatrix n) (w u : ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hH : (replacementNoise r t Z u).PosDef)
    (hU : HasDerivAt (fun v => h0 (mixtureDensity p A (replacementNoise r t Z v)))
      (fisher p A (replacementNoise r t Z u)).trace u) :
    HasDerivAt (localVertex p A B L r t α β Z w).U (localVertex p A B L r t α β Z w |>.j u) u := by
  let K (v : ℝ) : CovMatrix n := (r + v) • 1 + covariance p A + t • Z
  have hK : (K u).PosDef := by
    simpa only [K, replacementNoise, add_assoc, add_comm (covariance p A)] using
      reference_posDef p A hp hH
  have hdK : HasDerivAt K 1 u :=
    hasDerivAt_matrix_add_const
      (hasDerivAt_matrix_add_const (hasDerivAt_unitNoise r u) (covariance p A)) (t • Z)
  have hl := hasDerivAt_log_det hdK hK.det_pos.ne'
  simp only [one_mul] at hl
  simp only [localVertex, relativeFisher, Matrix.trace_sub]
  exact hU.sub hl

theorem hasDerivAt_localVertex_V (p : Ω → ℝ) (A B L : Ω → Space n) (r t α β : ℝ)
    (Z : CovMatrix n) (w u : ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hH : (replacementNoise r t Z u).PosDef)
    (hV : HasDerivAt (fun v => h0 (mixtureDensity p
      (fun ω => A ω + Real.sqrt t • L ω) ((r + v) • 1)))
      (fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace u) :
    HasDerivAt (localVertex p A B L r t α β Z w).V
      ((fisher p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)).trace -
        (((r + u) • (1 : CovMatrix n) + covariance p A + t • Z)⁻¹).trace) u := by
  let K (v : ℝ) : CovMatrix n := (r + v) • 1 + covariance p A + t • Z
  have hK : (K u).PosDef := by
    simpa only [K, replacementNoise, add_assoc, add_comm (covariance p A)] using
      reference_posDef p A hp hH
  have hdK : HasDerivAt K 1 u :=
    hasDerivAt_matrix_add_const
      (hasDerivAt_matrix_add_const (hasDerivAt_unitNoise r u) (covariance p A)) (t • Z)
  have hl := hasDerivAt_log_det hdK hK.det_pos.ne'
  simp only [one_mul] at hl
  exact hV.sub hl

theorem hasDerivAt_localVertex_P (p : Ω → ℝ) (A B L : Ω → Space n) (r t α β : ℝ)
    (Z : CovMatrix n) (w x : ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hH : (segmentNoise r t Z x).PosDef)
    (hP : HasDerivAt (fun v => h0 (mixtureDensity p A (segmentNoise r t Z v)))
      ((fisher p A (segmentNoise r t Z x)) * (replacementNoise r t Z ((1 / 100) * t) - 1)).trace x) :
    HasDerivAt (localVertex p A B L r t α β Z w).P
      ((fisher p A (segmentNoise r t Z x) - (segmentNoise r t Z x + covariance p A)⁻¹) *
        (replacementNoise r t Z ((1 / 100) * t) - 1)).trace x := by
  let K (v : ℝ) : CovMatrix n := segmentNoise r t Z v + covariance p A
  let S := replacementNoise r t Z ((1 / 100) * t) - 1
  have hK := reference_posDef p A hp hH
  have hdK : HasDerivAt K S x :=
    hasDerivAt_matrix_add_const (hasDerivAt_segmentNoise r t Z x) (covariance p A)
  have hl := hasDerivAt_log_det hdK hK.det_pos.ne'
  rw [Matrix.trace_mul_comm S] at hl
  simp only [localVertex, Matrix.sub_mul, Matrix.trace_sub]
  exact hP.sub hl

/-- Assemble the scalar path certificate from the derivatives of the
three physical curves and the matching-covariance Fisher properties. -/
theorem localVertex_paths_of_derivatives (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) (hw : 0 ≤ w)
    (hjc : ContinuousOn (localVertex p A B L r t α β Z w).j (Icc 0 ((1 / 100) * t)))
    (hj0 : ∀ u ∈ Icc 0 ((1 / 100) * t), 0 ≤ (localVertex p A B L r t α β Z w).j u)
    (hU : ∀ u ∈ Icc 0 ((1 / 100) * t),
      HasDerivAt (localVertex p A B L r t α β Z w).U (localVertex p A B L r t α β Z w |>.j u) u)
    (hV : ∀ u ∈ Icc 0 ((1 / 100) * t),
      DifferentiableAt ℝ (localVertex p A B L r t α β Z w).V u)
    (hP : ∀ x ∈ Icc 0 1, DifferentiableAt ℝ (localVertex p A B L r t α β Z w).P x) :
    LupinHeat.Paths (localVertex p A B L r t α β Z w) (1 / 100) t := by
  exact
    { V0 := localVertex_V0 p A B L r t α β Z w
      P0 := localVertex_P0 p A B L r t α β Z w
      join := localVertex_join p A B L r t α β Z w
      w0 := hw
      jcont := hjc
      jnonneg := hj0
      Ucont := fun u hu => (hU u hu).continuousAt.continuousWithinAt
      Uder := fun u hu => hU u (Ioo_subset_Icc_self hu)
      Vcont := fun u hu => (hV u hu).continuousAt.continuousWithinAt
      Vdiff := fun u hu => hV u (Ioo_subset_Icc_self hu)
      Pcont := fun x hx => (hP x hx).continuousAt.continuousWithinAt
      Pdiff := fun x hx => hP x (Ioo_subset_Icc_self hx) }

end Networks.HeatFlow
