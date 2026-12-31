import Networks.DoveLinear
import Networks.DoveQuotientGraph
import Networks.DoveTransfer

/-! The normalized defect of a projection presentation realizes all its
equations in the quotient over every positive-dimensional assignment. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
namespace Networks.Dove

open Capacity.Edge Expansion.Projection

private theorem Linear.map_eval {A R T : Type}
    [Ring R] [Algebra ℚ R] [StarRing R] [Ring T] [Algebra ℚ T] [StarRing T]
    (f : R →⋆ₐ[ℚ] T) (X : A → R) (p : Linear A) :
    f (p.eval X) = p.eval (fun a => f (X a)) := by
  induction p <;> simp only [Linear.eval, map_zero, map_one, map_add, map_sub, map_mul,
    map_natCast, map_smul, *]

namespace Presentation

variable {A L Z : Type} (S : Presentation A L Z)

/-- Evaluate a zero-product row, with the indicated complement on the left. -/
def zeroEval {R : Type} [Ring R] (X : A → R) (z : Z) : R :=
  (if (S.zero z).2.1 then 1 - X (S.zero z).1 else X (S.zero z).1) * X (S.zero z).2.2

private theorem map_zeroEval {R T : Type}
    [Ring R] [Algebra ℚ R] [StarRing R] [Ring T] [Algebra ℚ T] [StarRing T]
    (f : R →⋆ₐ[ℚ] T) (X : A → R) (z : Z) :
    f (S.zeroEval X z) = S.zeroEval (fun a => f (X a)) z := by
  cases h : (S.zero z).2.1 <;> simp only [zeroEval, h, Bool.false_eq_true, ite_false,
    ite_true, map_mul, map_one, map_sub]

variable [Fintype L] [Fintype Z]

/-- Sum of squared normalized Frobenius errors of the presentation equations. -/
def defect {d : ℕ} (X : A → Assignment (Fin d)) : ℝ :=
  (∑ l, sqNorm ((S.linear l).eval (fun a => (X a).val))) +
    ∑ z, sqNorm (S.zeroEval (fun a => (X a).val) z)

theorem defect_nonneg {d : ℕ} (X : A → Assignment (Fin d)) : 0 ≤ S.defect X :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _)

/-- The reward bound for arbitrary orthogonal projection assignments. -/
def Sound (v C : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ X : A → Assignment (Fin d), rank (X S.reward) ≤ v + C * S.defect X

/-- Frobenius scale derived from the normalized presentation defect of one trial. -/
def scale (i : Trial A) : ℝ :=
  Real.sqrt i.dim * Real.sqrt (S.defect i.assign)

theorem scale_nonneg (i : Trial A) : 0 ≤ S.scale i :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private abbrev reps (a : A) : BoundedFamily (Trial.dim (O := A)) :=
  graphRep (n := Trial.dim) (fun t : Trial A => t.assign) a

private theorem quotient_vanishes (R : BoundedFamily (Trial.dim (O := A)))
    (h : ∀ i, sqNorm (R.atIndex i) ≤ S.defect i.assign) :
    quotientMap S.scale S.scale_nonneg R = 0 := by
  rw [← map_zero (quotientMap S.scale S.scale_nonneg), quotientMap_eq_iff]
  refine ⟨1, zero_le_one, fun i => ?_⟩
  change ‖R.atIndex i - 0‖ ≤ 1 * S.scale i
  rw [sub_zero, one_mul, scale]
  exact frobenius_norm_le_scaled_of_sqNorm_le (S.defect_nonneg i.assign) (h i)

/-- The assignment at each index gives an exact model after quotienting by the
presentation defect. The quotient uses all dimensions and assignments at once. -/
theorem models_all :
    S.Models (fun a => quotientMap S.scale S.scale_nonneg
      (graphRep (n := Trial.dim) (fun t : Trial A => t.assign) a)) := by
  refine ⟨fun a => ?_, fun l => ?_, fun z => ?_⟩
  · exact ⟨quotientProjection_star _ _ _ _, quotientProjection_mul_self _ _ _ _⟩
  · rw [← Linear.map_eval _ reps (S.linear l)]
    apply S.quotient_vanishes
    intro i
    change sqNorm (familyEval i ((S.linear l).eval reps)) ≤ _
    rw [Linear.map_eval]
    simp only [familyEval_apply, graphRep_atIndex]
    unfold defect
    exact (Finset.single_le_sum (fun l _ => sqNorm_nonneg
      ((S.linear l).eval (fun a => (i.assign a).val))) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _))
  · change S.zeroEval (fun a => quotientMap S.scale S.scale_nonneg (reps a)) z = 0
    rw [← S.map_zeroEval]
    apply S.quotient_vanishes
    intro i
    change sqNorm (familyEval i (S.zeroEval reps z)) ≤ _
    rw [S.map_zeroEval]
    simp only [familyEval_apply, graphRep_atIndex]
    unfold defect
    exact (Finset.single_le_sum (fun z _ => sqNorm_nonneg
      (S.zeroEval (fun a => (i.assign a).val) z)) (Finset.mem_univ z)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sqNorm_nonneg _))

#print axioms models_all

end Presentation
end Networks.Dove
