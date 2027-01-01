import Networks.DoveSyntax
import Networks.DoveCorners
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Spectral truncation of the approximate affine gate. -/

namespace Networks.Dove

open Matrix
open scoped Matrix MatrixOrder

noncomputable section

variable {n : ℕ}

private theorem spectral_cutoff {A : Mat n} (hA : 0 ≤ A) {s : ℝ} (hs : 0 ≤ s) :
    ∃ H : Mat n, Projection H ∧ (∀ D : Mat n, Commute A D → Commute H D) ∧
      s • H ≤ A ∧ (1 - H) * A ≤ s • 1 := by
  classical
  let f (x : ℝ) : ℝ := if s ≤ x then 1 else 0
  let g (x : ℝ) : ℝ := 1 - f x
  let H := cfc f A
  have ha : IsSelfAdjoint A := .of_nonneg hA
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) :=
    A.finite_real_spectrum.continuousOn g
  have hH : Projection H := by
    refine ⟨(cfc_predicate f A : IsSelfAdjoint _).star_eq, ?_⟩
    change cfc f A * cfc f A = cfc f A
    rw [← cfc_mul f f A (hc f) (hc f)]
    apply cfc_congr
    intro x _
    by_cases h : s ≤ x <;> simp [f, h]
  refine ⟨H, hH, fun D hD => hD.cfc_real f, ?_, ?_⟩
  · change s • cfc f A ≤ A
    rw [← cfc_const_mul s f A (hc f)]
    calc
      cfc (fun x => s * f x) A ≤ cfc (fun x : ℝ => x) A := by
        apply cfc_mono (hf := hc _) (hg := hc _)
        intro x hx
        by_cases h : s ≤ x
        · simp [f, h]
        · simpa [f, h] using spectrum_nonneg_of_nonneg hA hx
      _ = A := cfc_id' ℝ A ha
  · have hg : cfc g A = 1 - H := by
      change cfc (fun x => 1 - f x) A = _
      rw [cfc_sub (fun _ : ℝ => 1) f A (hc _) (hc _), cfc_const_one ℝ A ha]
    have hmul : cfc (fun x => g x * x) A = (1 - H) * A := by
      rw [cfc_mul g (fun x : ℝ => x) A (hc _) (hc _), hg, cfc_id' ℝ A ha]
    rw [← hmul, ← Algebra.algebraMap_eq_smul_one]
    apply cfc_le_algebraMap _ _ _ (hf := hc _) (ha := ha)
    intro x hx
    by_cases h : s ≤ x
    · simpa [f, g, h] using hs
    · simpa [f, g, h] using le_of_lt (lt_of_not_ge h)

private theorem complement_projection {P : Mat n} (hP : Projection P) :
    Projection (1 - P) := by
  refine ⟨by rw [star_sub, star_one, hP.selfAdjoint], ?_⟩
  rw [sub_mul, one_mul, mul_sub, mul_one, hP.idempotent, sub_self, sub_zero]

private theorem projection_psd {P : Mat n} (hP : Projection P) : P.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self P
  change (star P * P).PosSemidef at h
  rwa [hP.selfAdjoint, hP.idempotent] at h

private theorem sqNorm_trace_star (X : Mat n) :
    Capacity.Edge.sqNorm X = (star X * X).trace / (n : ℝ) := by
  simp only [Capacity.Edge.sqNorm, Capacity.Edge.tau, Fintype.card_fin,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

private theorem gram_projection_prod {P Q : Mat n} (hP : Projection P) (hQ : Projection Q) :
    star (P * Q) * (P * Q) = Q * P * Q := by
  rw [star_mul, hP.selfAdjoint, hQ.selfAdjoint]
  calc
    _ = Q * (P * P) * Q := by noncomm_ring
    _ = _ := by rw [hP.idempotent]

private theorem trace_compress_proj {P : Mat n} (hP : Projection P) (A : Mat n) :
    (P * A * P).trace = (A * P).trace := by
  rw [trace_mul_cycle, hP.idempotent, trace_mul_comm]

/-- A spectral cutoff gives a projection commuting with the gate and controls
its two forbidden overlaps by the cutoff and the original residual. -/
theorem approximate_gate (D P Q : Mat n) (hd : Projection D) (hp : Projection P)
    (hq : Projection Q) (hpq : P * Q = 0) (t : ℝ) (ht : 0 < t) :
    ∃ H : Mat n, Projection H ∧ Commute H D ∧
      Capacity.Edge.sqNorm ((1 - H) * Q) ≤ 4 * t ^ 2 ∧
      Capacity.Edge.sqNorm (H * P) ≤ 4 * Capacity.Edge.sqNorm (P * D * Q) / t ^ 2 := by
  let E := 1 - D
  let A := D * Q * D + E * Q * E
  let T := P * D * Q
  let s := t ^ 2
  have hs : 0 < s := pow_pos ht 2
  have he : Projection E := complement_projection hd
  have hDE : D * E = 0 := by simp only [E, mul_sub, mul_one, hd.idempotent, sub_self]
  have hED : E * D = 0 := by simp only [E, sub_mul, one_mul, hd.idempotent, sub_self]
  have hsum : D + E = 1 := by dsimp [E]; abel
  have hApos : 0 ≤ A := Matrix.PosSemidef.nonneg <| by
    have compress (F : Mat n) (hf : Projection F) : (F * Q * F).PosSemidef := by
      have h := (projection_psd hq).conjTranspose_mul_mul_same F
      change (star F * Q * F).PosSemidef at h
      rwa [hf.selfAdjoint] at h
    exact (compress D hd).add (compress E he)
  have hAD : Commute A D := by
    change A * D = D * A
    calc
      A * D = D * Q * D := by
        rw [show A = D * Q * D + E * Q * E from rfl, add_mul, mul_assoc (D * Q),
          mul_assoc (E * Q), hd.idempotent, hED, mul_zero, add_zero]
      _ = D * A := by
        simp only [A, mul_add, ← mul_assoc, hd.idempotent, hDE, zero_mul, add_zero]
  obtain ⟨H, hH, hcomm, hretain, hthrow⟩ := spectral_cutoff hApos hs.le
  let C := 1 - H
  have hC : Projection C := complement_projection hH
  have hHD : Commute H D := hcomm D hAD
  have hCD : Commute C D := (Commute.one_left D).sub_left hHD
  have hCE : Commute C E := (Commute.one_right C).sub_right hCD
  have htrace : (C * A).trace = (C * Q).trace := by
    have cycle (F : Mat n) (hf : Projection F) (hCF : Commute C F) :
        (C * (F * Q * F)).trace = (C * F * Q).trace := by
      simp only [← mul_assoc]
      rw [trace_mul_comm (C * F * Q) F]
      simp only [← mul_assoc, hCF.symm.eq, mul_assoc C F F, hf.idempotent]
    rw [show C * A = C * (D * Q * D) + C * (E * Q * E) by simp only [A, mul_add],
      trace_add, cycle D hd hCD, cycle E he hCE, ← trace_add, ← add_mul, ← mul_add,
      hsum, mul_one]
  have hdiscard : (C * A).trace ≤ s * (n : ℝ) := by
    have hr := (Matrix.le_iff.mp hthrow).trace_nonneg
    rw [trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin] at hr
    exact sub_nonneg.mp hr
  have hfirst : Capacity.Edge.sqNorm (C * Q) ≤ s := by
    rw [sqNorm_trace_star, gram_projection_prod hC hq, trace_compress_proj hq C, ← htrace]
    have h := div_le_div_of_nonneg_right hdiscard (Nat.cast_nonneg n)
    by_cases hn : (n : ℝ) = 0
    · simpa [hn] using hs.le
    · rwa [mul_div_cancel_right₀ _ hn] at h
  have hPEQ : P * E * Q = -T := by
    simp only [E, mul_sub, mul_one, sub_mul, hpq, zero_sub, T]
  have hPAP : P * A * P = T * star T + T * star T := by
    have gram (F : Mat n) (hf : Projection F) :
        P * (F * Q * F) * P = (P * F * Q) * star (P * F * Q) := by
      simp only [star_mul, hq.selfAdjoint, hf.selfAdjoint, hp.selfAdjoint]
      calc
        _ = P * F * (Q * Q) * F * P := by rw [hq.idempotent]; noncomm_ring
        _ = _ := by noncomm_ring
    simp only [A, mul_add, add_mul, gram D hd, gram E he, hPEQ, star_neg, neg_mul_neg, T]
  have hretained : s * (P * H * P).trace ≤ 2 * (star T * T).trace := by
    have h := ((Matrix.le_iff.mp hretain).conjTranspose_mul_mul_same P).trace_nonneg
    change 0 ≤ (star P * (A - s • H) * P).trace at h
    rw [hp.selfAdjoint, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
      trace_smul, smul_eq_mul, hPAP, trace_add, trace_mul_comm T (star T)] at h
    linarith
  have hTpos : 0 ≤ Capacity.Edge.sqNorm T := by
    rw [sqNorm_trace_star]
    exact div_nonneg (posSemidef_conjTranspose_mul_self T).trace_nonneg (Nat.cast_nonneg _)
  have hsecond : Capacity.Edge.sqNorm (H * P) ≤ 2 * Capacity.Edge.sqNorm T / s := by
    rw [sqNorm_trace_star, gram_projection_prod hH hp, sqNorm_trace_star]
    calc
      _ ≤ (2 * (star T * T).trace / s) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        apply (le_div_iff₀ hs).mpr
        rwa [mul_comm _ s]
      _ = _ := by ring
  refine ⟨H, hH, hHD, hfirst.trans ?_, hsecond.trans ?_⟩
  · change t ^ 2 ≤ 4 * t ^ 2
    nlinarith [sq_nonneg t]
  · apply div_le_div_of_nonneg_right _ hs.le
    linarith

end

end Networks.Dove
