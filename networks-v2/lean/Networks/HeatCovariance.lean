import Letters.Channel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The covariance and energy of a vector drawn from a finite law. -/

noncomputable section

open scoped BigOperators
open Letters.Channel Matrix

namespace Networks.Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The expectation of a vector under finite weights. -/
def mean (p : Ω → ℝ) (X : Ω → Space n) : Space n :=
  WithLp.toLp 2 (fun i => ∑ ω, p ω * X ω i)

@[simp] theorem mean_apply (p : Ω → ℝ) (X : Ω → Space n) (i : Fin n) :
    mean p X i = ∑ ω, p ω * X ω i := rfl

/-- Subtract the same mean vector at each atom. -/
def center (p : Ω → ℝ) (X : Ω → Space n) (ω : Ω) : Space n :=
  X ω - mean p X

@[simp] theorem center_apply (p : Ω → ℝ) (X : Ω → Space n) (ω : Ω) (i : Fin n) :
    center p X ω i = X ω i - mean p X i := rfl

/-- Finite expected squared norm. -/
def power (p : Ω → ℝ) (X : Ω → Space n) : ℝ :=
  ∑ ω, p ω * ‖X ω‖ ^ 2

/-- The covariance matrix uses the actual joint law of the signal coordinates. -/
def covariance (p : Ω → ℝ) (X : Ω → Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ ω, p ω * (center p X ω i * center p X ω j)

theorem mean_center (p : Ω → ℝ) (X : Ω → Space n) (hp : ∑ ω, p ω = 1) :
    mean p (center p X) = 0 := by
  ext i
  change mean p (center p X) i = (0 : Space n) i
  simp only [mean_apply, PiLp.zero_apply, center_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hp, one_mul, ← mean_apply, sub_self]

theorem center_eq_of_mean_zero (p : Ω → ℝ) (X : Ω → Space n) (hX : mean p X = 0) :
    center p X = X := by
  funext ω
  simp [center, hX]

theorem center_center (p : Ω → ℝ) (X : Ω → Space n) (hp : ∑ ω, p ω = 1) :
    center p (center p X) = center p X :=
  center_eq_of_mean_zero p (center p X) (mean_center p X hp)

theorem covariance_center (p : Ω → ℝ) (X : Ω → Space n) (hp : ∑ ω, p ω = 1) :
    covariance p (center p X) = covariance p X := by
  ext i j
  unfold covariance
  have hc (ω : Ω) : center p (center p X) ω = center p X ω :=
    congrFun (center_center p X hp) ω
  simp_rw [hc]

theorem covariance_isHermitian (p : Ω → ℝ) (X : Ω → Space n) :
    (covariance p X).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, covariance]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- Projection of a signal onto a real coordinate direction. -/
def component (x : Fin n → ℝ) (v : Space n) : ℝ :=
  ∑ i, x i * v i

theorem covariance_quad (p : Ω → ℝ) (X : Ω → Space n) (x : Fin n → ℝ) :
    x ⬝ᵥ (covariance p X *ᵥ x) = ∑ ω, p ω * component x (center p X ω) ^ 2 := by
  simp only [dotProduct, mulVec, covariance, component, pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem covariance_posSemidef (p : Ω → ℝ) (X : Ω → Space n) (hp : ∀ ω, 0 ≤ p ω) :
    (covariance p X).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covariance_isHermitian p X)
  intro x
  rw [star_trivial, covariance_quad]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)

private theorem norm_sq_coords (v : Space n) : ‖v‖ ^ 2 = ∑ i, (v i)^2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem trace_covariance (p : Ω → ℝ) (X : Ω → Space n) :
    Matrix.trace (covariance p X) = power p (center p X) := by
  unfold power
  simp_rw [norm_sq_coords, Finset.mul_sum, pow_two]
  exact Finset.sum_comm (f := fun i ω => p ω * (center p X ω i * center p X ω i))

theorem trace_covariance_of_mean_zero (p : Ω → ℝ) (X : Ω → Space n) (hX : mean p X = 0) :
    Matrix.trace (covariance p X) = power p X := by
  rw [trace_covariance, center_eq_of_mean_zero p X hX]

/-- The mean shift removes precisely the squared norm of the mean. -/
theorem power_center (p : Ω → ℝ) (X : Ω → Space n) (hp : ∑ ω, p ω = 1) :
    power p (center p X) = power p X - ‖mean p X‖ ^ 2 := by
  simp only [power, norm_sq_coords, Finset.mul_sum, center_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let m := mean p X i
  change (∑ ω, p ω * (X ω i - m)^2) = (∑ ω, p ω * (X ω i)^2) - m^2
  have hexpand (ω : Ω) :
      p ω * (X ω i - m)^2 = p ω * (X ω i)^2 - (2*m) * (p ω * X ω i) + p ω * m^2 := by
    ring
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul]
  rw [← mean_apply]
  change _ - (2*m) * m + m^2 = _
  ring

theorem power_center_le (p : Ω → ℝ) (X : Ω → Space n) (hp : ∑ ω, p ω = 1) :
    power p (center p X) ≤ power p X := by
  rw [power_center p X hp]
  exact sub_le_self _ (sq_nonneg _)

theorem component_center (p : Ω → ℝ) (X : Ω → Space n) (x : Fin n → ℝ) (ω : Ω) :
    component x (center p X ω) =
      component x (X ω) - ∑ z, p z * component x (X z) := by
  simp only [component, center_apply, mul_sub, Finset.sum_sub_distrib, mean_apply, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem component_center_mean (p : Ω → ℝ) (X : Ω → Space n) (x : Fin n → ℝ)
    (hp : ∑ ω, p ω = 1) : ∑ ω, p ω * component x (center p X ω) = 0 := by
  simp only [component_center, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hp, one_mul, sub_self]

theorem mean_smul (p : Ω → ℝ) (X : Ω → Space n) (a : ℝ) :
    mean p (fun ω => a • X ω) = a • mean p X := by
  ext i
  change mean p (fun ω => a • X ω) i = (a • mean p X) i
  simp only [mean_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem component_smul (x : Fin n → ℝ) (a : ℝ) (v : Space n) :
    component x (a • v) = a * component x v := by
  simp only [component, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem component_add (x : Fin n → ℝ) (v w : Space n) :
    component x (v + w) = component x v + component x w := by
  simp only [component, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

theorem component_sum {ι : Type*} (x : Fin n → ℝ) (s : Finset ι) (v : ι → Space n) :
    component x (∑ i ∈ s, v i) = ∑ i ∈ s, component x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [component]
  | insert i s hi ih => simp only [Finset.sum_insert hi, component_add, ih]

theorem component_center_smul (p : Ω → ℝ) (X : Ω → Space n)
    (x : Fin n → ℝ) (ω : Ω) (a : ℝ) :
    component x (center p (fun ω => a • X ω) ω) =
      a * component x (center p X ω) := by
  simp only [component_center, component_smul, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem component_center_sum {ι : Type*} (p : Ω → ℝ) (X : ι → Ω → Space n)
    (x : Fin n → ℝ) (s : Finset ι) (ω : Ω) :
    component x (center p (fun ω => ∑ i ∈ s, X i ω) ω) =
      ∑ i ∈ s, component x (center p (X i) ω) := by
  simp only [component_center, component_sum, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end Networks.Heat
