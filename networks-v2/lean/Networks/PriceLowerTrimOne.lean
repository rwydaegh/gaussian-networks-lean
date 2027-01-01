import Networks.PriceLowerBase
import Mathlib.Analysis.Matrix.Hermitian

/-! Remove individual unit directions from the range of a projection.
The decrease in the overlap with another projection is the squared
norm of the corresponding projected unit vector, divided by dimension. -/

noncomputable section

namespace Networks.Price.Trim

open Letters.Channel Matrix Capacity.Edge
open Networks.Expansion.Projection

variable {d : ℕ}

private theorem dot_self (u : Space d) :
    (⇑u ⬝ᵥ ⇑u) = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

private theorem trace_unit (P : Assignment (Fin d)) (u : Space d) :
    (P.val * vecMulVec (⇑u) (⇑u)).trace = ‖P.val.toEuclideanLin u‖ ^ 2 := by
  have eq : P.val * vecMulVec (⇑u) (⇑u) * P.val =
      vecMulVec (P.val *ᵥ ⇑u) (P.val *ᵥ ⇑u) := by
    rw [mul_vecMulVec, vecMulVec_mul]
    congr 1
    rw [← mulVec_transpose, P.property.1]
  rw [← dot_self]
  change _ = (P.val *ᵥ ⇑u) ⬝ᵥ (P.val *ᵥ ⇑u)
  rw [← trace_vecMulVec, ← eq, trace_mul_comm _ P.val, ← Matrix.mul_assoc,
    P.property.2]

theorem contraction (P : Assignment (Fin d)) (u : Space d) :
    ‖P.val.toEuclideanLin u‖ ≤ ‖u‖ := by
  let Q : Assignment (Fin d) := ⟨1 - P.val, complement_projection P.val P.property⟩
  have h := trace_unit Q u
  change ((1 - P.val) * _).trace = _ at h
  rw [sub_mul, one_mul, trace_sub, trace_vecMulVec, dot_self, trace_unit] at h
  nlinarith only [h, sq_nonneg ‖Q.val.toEuclideanLin u‖, norm_nonneg u]

theorem contract_right (P Q : Assignment (Fin d)) (h : Q.val * P.val = Q.val)
    (u : Space d) : ‖Q.val.toEuclideanLin u‖ ≤ ‖P.val.toEuclideanLin u‖ := by
  have he : Q.val.toEuclideanLin (P.val.toEuclideanLin u) = Q.val.toEuclideanLin u := by
    ext i
    change (Q.val *ᵥ P.val *ᵥ ⇑u) i = (Q.val *ᵥ ⇑u) i
    rw [Matrix.mulVec_mulVec, h]
  exact he ▸ contraction Q (P.val.toEuclideanLin u)

theorem remove (Q : Assignment (Fin d)) (u : Space d) (hu : ‖u‖ = 1)
    (hq : Q.val.toEuclideanLin u = u) :
    ∃ R : Assignment (Fin d), R.val * Q.val = R.val ∧
      rank R = rank Q - 1 / d ∧
      ∀ P : Assignment (Fin d),
        overlap P R = overlap P Q - ‖P.val.toEuclideanLin u‖ ^ 2 / d := by
  let D := vecMulVec (⇑u) (⇑u)
  have ht : Dᵀ = D := transpose_vecMulVec _ _
  have hid : D * D = D := by
    rw [show D = vecMulVec (⇑u) (⇑u) by rfl, vecMulVec_mul_vecMulVec,
      dot_self, hu, one_pow, one_smul]
  have hfix : Q.val * D = D := by
    have eq : Q.val *ᵥ ⇑u = ⇑u := congrArg (fun x : Space d => ⇑x) hq
    unfold D
    rw [mul_vecMulVec, eq]
  have hfix' : D * Q.val = D := by
    simpa only [transpose_mul, ht, Q.property.1] using congrArg transpose hfix
  have hr : IsProjection (Q.val - D) := by
    constructor
    · rw [transpose_sub, ht, Q.property.1]
    · rw [sub_mul, mul_sub, mul_sub, Q.property.2, hfix, hfix', hid, sub_self, sub_zero]
  refine ⟨⟨Q.val - D,hr⟩, ?_, ?_, ?_⟩
  · exact (show (Q.val - D) * Q.val = Q.val - D by rw [sub_mul, Q.property.2, hfix'])
  · simp only [Expansion.Projection.rank, tau, trace_sub, D, trace_vecMulVec, dot_self, hu, one_pow,
      Fintype.card_fin, sub_div]
  · intro P
    simp only [overlap, tau, mul_sub, trace_sub, D, trace_unit, Fintype.card_fin, sub_div]

end Networks.Price.Trim
