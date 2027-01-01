import Capacity.CovarianceTransport
import Letters.CenterChannel

/-! Second moments of finite-dimensional vectors on a common probability space. -/

noncomputable section

namespace Networks.CutCovariance

open Letters.Channel Matrix MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {m n : ℕ} {X : Ω → Space m}

/-- The uncentered matrix of second moments of a vector. -/
def secondMoment (μ : Measure Ω) (X : Ω → Space m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ

/-- The covariance matrix of the vector, including for singular input laws. -/
def covariance (μ : Measure Ω) (X : Ω → Space m) : Matrix (Fin m) (Fin m) ℝ :=
  secondMoment μ (fun ω => X ω - ∫ u, X u ∂μ)

variable [IsProbabilityMeasure μ]

def channelInput (hX : Measurable X) (h₂ : MemLp X 2 μ) : Letters.Channel.Input m where
  Ω := Ω
  μ := μ
  W := Unit
  label := fun _ => ()
  X := X
  measurable_label := measurable_const
  measurable_X := hX
  energy := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp h₂

theorem secondMoment_posSemidef (hX : Measurable X) (h₂ : MemLp X 2 μ) :
    (secondMoment μ X).PosSemidef :=
  Capacity.Channel.secondMoment_posSemidef (channelInput hX h₂)

theorem covariance_posSemidef (hX : Measurable X) (h₂ : MemLp X 2 μ) :
    (covariance μ X).PosSemidef :=
  Capacity.Channel.secondMoment_posSemidef (channelInput hX h₂).centered

theorem covariance_trace_le (hX : Measurable X) (h₂ : MemLp X 2 μ) :
    (covariance μ X).trace ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  change (Capacity.Channel.secondMoment (channelInput hX h₂).centered).trace ≤ _
  rw [Capacity.Channel.trace_secondMoment]
  exact Letters.Quantize.centered_power_le h₂

theorem covariance_trace_le_card (hX : Measurable X) (h₂ : MemLp X 2 μ)
    (hpower : ∀ i : Fin m, (∫ ω, (X ω i) ^ 2 ∂μ) ≤ 1) :
    (covariance μ X).trace ≤ m := by
  apply (covariance_trace_le hX h₂).trans
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ
    (fun i _ => (Capacity.Channel.memLp_coordinate h₂ i).integrable_sq)]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpower i)

theorem secondMoment_linear (B : Matrix (Fin n) (Fin m) ℝ) (h₂ : MemLp X 2 μ) :
    secondMoment μ (fun ω => B.toEuclideanLin (X ω)) =
      B * secondMoment μ X * Bᵀ := by
  ext i j
  have he (ω : Ω) (k : Fin n) : B.toEuclideanLin (X ω) k = ∑ a, B k a * X ω a := rfl
  have hi (a b : Fin m) :
      Integrable (fun ω => (B i a * B j b) * (X ω a * X ω b)) μ :=
    ((Capacity.Channel.memLp_coordinate h₂ a).integrable_mul
      (Capacity.Channel.memLp_coordinate h₂ b)).const_mul _
  have hform (ω : Ω) : B.toEuclideanLin (X ω) i * B.toEuclideanLin (X ω) j =
      ∑ a, ∑ b, (B i a * B j b) * (X ω a * X ω b) := by
    rw [he, he, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [secondMoment, of_apply, hform, Matrix.mul_apply, transpose_apply]
  rw [integral_finsetSum Finset.univ
    (fun a _ => integrable_finsetSum Finset.univ (fun b _ => hi a b))]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum Finset.univ (fun b _ => hi a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  ring

/-- The rectangular crossing map transports covariance by congruence. -/
theorem covariance_linear (B : Matrix (Fin n) (Fin m) ℝ) (h₂ : MemLp X 2 μ) :
    covariance μ (fun ω => B.toEuclideanLin (X ω)) =
      B * covariance μ X * Bᵀ := by
  let L := B.toEuclideanLin.toContinuousLinearMap
  have hmean : (∫ ω, B.toEuclideanLin (X ω) ∂μ) = B.toEuclideanLin (∫ ω, X ω ∂μ) :=
    L.integral_comp_comm (h₂.integrable (by norm_num))
  unfold covariance
  rw [hmean]
  have he (ω : Ω) : B.toEuclideanLin (X ω) - B.toEuclideanLin (∫ u, X u ∂μ) =
      B.toEuclideanLin (X ω - ∫ u, X u ∂μ) := (map_sub _ _ _).symm
  simp_rw [he]
  exact secondMoment_linear B (h₂.sub (memLp_const _))

end Networks.CutCovariance
