import Networks.MatrixGlobalSyntax
import Networks.DoveOrthogonal

/-! Domain conversions for the raw polynomial clock. -/

noncomputable section

namespace Networks.MatrixGlobal

open Networks.MatrixClock Networks.MatrixProgram Matrix
open scoped Matrix

variable {N : ℕ} {Q ι κ : Type}

section OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- The polynomial domain uses a PSD certificate for the Euclidean operator norm. -/
theorem contraction_iff_psd (X : Mat N) : Contraction X ↔ (1 - Xᵀ * X).PosSemidef :=
  (Dove.isContraction_iff_norm_le_one X).symm

/-- Restricting to the PSD domain is stable under projection and adjoint-square types. -/
theorem kind_contraction {k : Dove.Kind} {X : Mat N} (h : k.Valid X) : Contraction X := by
  cases k with
  | proj => exact contraction_projection h
  | contr => exact (contraction_iff_psd X).mpr h
  | symm => exact (contraction_iff_psd X).mpr h.2

theorem unitary_contraction (U : unitary (Mat N)) : Contraction (U : Mat N) := by
  change ‖(U : Mat N)‖ ≤ 1
  rw [← mul_one (U : Mat N), CStarRing.norm_coe_unitary_mul]
  exact contraction_one

theorem scaled_contraction {X : Mat N} {a : ℝ} (hX : Contraction X) (ha : |a| ≤ 1) :
    Contraction (a • X) := by
  change ‖a • X‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using (show ‖X‖ ≤ 1 from hX)

end OperatorNorm

theorem clock_contraction {P A : Mat N} (hP : Capacity.Edge.IsProjection P)
    (hA : Contraction A) : Contraction (clockMatrix P A) := by
  let S := (1 : Mat N) - P
  let C := (1 / 2 : ℝ) • (S * A * S)
  have hS : Contraction S := contraction_complement hP
  have hC : Contraction C := scaled_contraction ((hS.mul hA).mul hS) (by norm_num)
  have hSt : Sᵀ = S := by simp [S, hP.1]
  have hSP : S * P = 0 := by simp [S, sub_mul, hP.2]
  have hPS : P * S = 0 := by simp [S, mul_sub, hP.2]
  have hSS : S * S = S := by change S * (1 - P) = S; rw [mul_sub, mul_one, hSP, sub_zero]
  have hPC : P * C = 0 := by
    change P * ((1 / 2 : ℝ) • (S * A * S)) = 0
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hPS, zero_mul, zero_mul, smul_zero]
  have hCtP : Cᵀ * P = 0 := by
    simpa only [transpose_mul, hP.1, transpose_zero] using congrArg Matrix.transpose hPC
  have hCS : C * S = C := by
    change (1 / 2 : ℝ) • (S * A * S) * S = _
    rw [smul_mul_assoc, mul_assoc (S * A) S S, hSS]
  have hSCt : S * Cᵀ = Cᵀ := by
    simpa only [transpose_mul, hSt] using congrArg Matrix.transpose hCS
  have hCpsd := (contraction_iff_psd C).mp hC
  apply (contraction_iff_psd _).mpr
  have he : 1 - (P + C)ᵀ * (P + C) = S * (1 - Cᵀ * C) * S := by
    rw [transpose_add, hP.1, add_mul, mul_add, mul_add, hP.2, hPC, hCtP, add_zero, zero_add]
    have hSstep : S * (1 - Cᵀ * C) * S = S - Cᵀ * C := by
      calc
        _ = S * S - (S * Cᵀ) * (C * S) := by noncomm_ring
        _ = _ := by rw [hSS, hSCt, hCS]
    rw [hSstep]
    change (1 : Mat N) - (P + Cᵀ * C) = (1 - P) - Cᵀ * C
    abel
  change (1 - (P + C)ᵀ * (P + C)).PosSemidef
  rw [he]
  simpa only [conjTranspose_eq_transpose_of_trivial, hSt, mul_assoc] using hCpsd.conjTranspose_mul_mul_same S

@[simp] theorem localAssignment_inc (period : ℕ) (x : Assignment N Q ι κ) :
    localAssignment period x .inc = (period : ℝ)⁻¹ • clock.eval x := by
  simp [localAssignment, localExpr, Dove.Expr.eval]

@[simp] theorem localAssignment_K (period : ℕ) (x : Assignment N Q ι κ) :
    localAssignment period x .K = (x (.local .K))ᵀ * x (.local .K) := rfl

@[simp] theorem localAssignment_C (period : ℕ) (x : Assignment N Q ι κ) (i : κ) :
    localAssignment period x (.C i) = (x (.local (.C i)))ᵀ * x (.local (.C i)) := rfl

@[simp] theorem localAssignment_B (period : ℕ) (x : Assignment N Q ι κ) (i : κ) :
    localAssignment period x (.B i) = (x (.local (.B i)))ᵀ * x (.local (.B i)) := rfl

theorem localAssignment_contraction (types : ι → LetterKind) (period : ℕ) (hperiod : 0 < period)
    (x : Assignment N Q ι κ) (hx : ∀ v, (rawKind types v).Valid (x v)) :
    ∀ v, Contraction (localAssignment period x v) := by
  have hall (v : Var Q ι κ) : Contraction (x v) := kind_contraction (hx v)
  have hp : Capacity.Edge.IsProjection (x .root) := hx .root
  intro v
  cases v with
  | inc =>
    rw [localAssignment_inc, eval_clock]
    apply scaled_contraction (clock_contraction hp ((hall .seed).transpose.mul (hall .seed)))
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hperiod)
  | K => exact (hall (.local .K)).transpose.mul (hall (.local .K))
  | C i => exact (hall (.local (.C i))).transpose.mul (hall (.local (.C i)))
  | B i => exact (hall (.local (.B i))).transpose.mul (hall (.local (.B i)))
  | U => exact hall (.local .U)
  | H => exact hall (.local .H)
  | Z => exact hall (.local .Z)
  | Y => exact hall (.local .Y)
  | P q => exact hall (.local (.P q))
  | F i => exact hall (.local (.F i))
  | X l => exact hall (.local (.X l))

end Networks.MatrixGlobal
