import Networks.CutCovarianceNetwork

/-! A per-receiver ceiling under individual transmitter power constraints. -/

noncomputable section

namespace Networks.CutCovariance

open Letters.Channel Matrix MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m n : ℕ} {X : Ω → Space m}

private theorem abs_covariance_le_one (h₂ : MemLp X 2 μ)
    (hpower : ∀ i : Fin m, (∫ ω, (X ω i) ^ 2 ∂μ) ≤ 1) (i j : Fin m) :
    |covariance μ X i j| ≤ 1 := by
  let Y := fun ω => X ω - ∫ u, X u ∂μ
  have hY : MemLp Y 2 μ := h₂.sub (memLp_const _)
  have he (k : Fin m) : (∫ ω, (Y ω k) ^ 2 ∂μ) ≤ 1 := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k
    have hc := L.integral_comp_comm (h₂.integrable (by norm_num))
    change (∫ ω, X ω k ∂μ) = (∫ ω, X ω ∂μ) k at hc
    have hk := Letters.Quantize.centered_power_le (Capacity.Channel.memLp_coordinate h₂ k)
    simp only [Real.norm_eq_abs, sq_abs] at hk
    simpa only [Y, PiLp.sub_apply, ← hc] using hk.trans (hpower k)
  have hYi := Capacity.Channel.memLp_coordinate hY i
  have hYj := Capacity.Channel.memLp_coordinate hY j
  have hsq := hYi.integrable_sq.add hYj.integrable_sq
  change |∫ ω, Y ω i * Y ω j ∂μ| ≤ 1
  calc
    _ ≤ ∫ ω, |Y ω i * Y ω j| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((Y ω i) ^ 2 + (Y ω j) ^ 2) / 2 ∂μ := by
      refine integral_mono (hYi.integrable_mul hYj).abs (hsq.div_const _) fun ω => ?_
      change |Y ω i * Y ω j| ≤ ((Y ω i) ^ 2 + (Y ω j) ^ 2) / 2
      rw [abs_mul]
      nlinarith only [sq_nonneg (|Y ω i| - |Y ω j|), sq_abs (Y ω i), sq_abs (Y ω j)]
    _ ≤ 1 := by
      rw [integral_div, integral_add hYi.integrable_sq hYj.integrable_sq]
      linarith only [he i, he j]

private theorem quadratic_row_le (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin m) ℝ) (hK : ∀ a b, |K a b| ≤ 1) (i : Fin n) :
    (B * K * Bᵀ) i i ≤ (∑ j, |B i j|) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  calc
    B i b * K b a * B i a ≤ |B i b * K b a * B i a| := le_abs_self _
    _ = |B i b| * |K b a| * |B i a| := by rw [abs_mul, abs_mul]
    _ ≤ |B i b| * |B i a| := by
      calc
        _ ≤ |B i b| * 1 * |B i a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK b a) (abs_nonneg _))
            (abs_nonneg _)
        _ = _ := by rw [mul_one]

/-- Row-wise bound on a correlated-input Gaussian capacity expression. -/
theorem log_det_le_sum_rows (B : Matrix (Fin n) (Fin m) ℝ)
    (hX : Measurable X) (h₂ : MemLp X 2 μ)
    (hpower : ∀ i : Fin m, (∫ ω, (X ω i) ^ 2 ∂μ) ≤ 1) :
    Real.log (1 + B * covariance μ X * Bᵀ).det ≤
      ∑ i, Real.log (1 + (∑ j, |B i j|) ^ 2) := by
  let K := covariance μ X
  let A := 1 + B * K * Bᵀ
  have hS : (B * K * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (covariance_posSemidef hX h₂).mul_mul_conjTranspose_same B
  have hA : A.PosDef := PosDef.one.add_posSemidef hS
  refine (Lupin.logDet_diagonal_bound hA).trans (Finset.sum_le_sum fun i _ => ?_)
  refine Real.log_le_log hA.diag_pos ?_
  have hi := quadratic_row_le B K (abs_covariance_le_one h₂ hpower) i
  simpa only [A, Matrix.add_apply, Matrix.one_apply_eq] using add_le_add (le_refl (1 : ℝ)) hi

end Networks.CutCovariance

namespace Networks.FullRelayChannel

open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure (Option ι → ℝ)}

/-- The sum of row ceilings bounds the information across the cut. -/
theorem cutInformation_le_sum_rows (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    (H.cutInformation μ S).toReal ≤
      (∑ i, Real.log (1 + (∑ j, |H.cutMatrix S i j|) ^ 2)) / 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  refine (H.cutInformation_le hμ S).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact CutCovariance.log_det_le_sum_rows (H.cutMatrix S) (measurable_cutInput S)
    (memLp_cutInput hμ S) fun _ => (hμ.2 _).2

end Networks.FullRelayChannel
