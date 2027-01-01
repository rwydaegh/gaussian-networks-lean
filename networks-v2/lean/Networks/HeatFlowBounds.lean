import Networks.HeatFlowData
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Polynomial Gaussian envelopes for entropy, Fisher information and the
derivatives of the density. -/

noncomputable section

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators

namespace Networks.HeatFlow

open Heat

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

private theorem integrable_radial_exp {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : Space n => Real.exp (-c * ‖y‖ ^ 2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin n) (b := (c : ℂ)) (by simpa) 0 (0 : Space n)
  convert hi.norm using 1
  ext y
  simp [Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re]

/-- Every polynomial in the squared norm is integrable against a decaying
Gaussian envelope, including in dimension zero. -/
theorem integrable_radial_poly (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Integrable (fun y : Space n => (1 + ‖y‖ ^ 2) ^ k * Real.exp (-c * ‖y‖ ^ 2)) := by
  let a := c / (2 * ((k : ℝ) + 1))
  have ha : 0 < a := by unfold a; positivity
  have hak : (k : ℝ) * a ≤ c / 2 := by
    unfold a
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))).2
    nlinarith only [hc]
  refine ((integrable_radial_exp (n := n) (half_pos hc)).const_mul ((1 + a⁻¹) ^ k)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he := Real.add_one_le_exp (a * ‖y‖ ^ 2)
  have hy : ‖y‖ ^ 2 ≤ a⁻¹ * Real.exp (a * ‖y‖ ^ 2) := by
    apply (le_inv_mul_iff₀ ha).2
    linarith
  have h1 : (1 : ℝ) ≤ Real.exp (a * ‖y‖ ^ 2) := Real.one_le_exp (by positivity)
  have hb : 1 + ‖y‖ ^ 2 ≤ (1 + a⁻¹) * Real.exp (a * ‖y‖ ^ 2) := by
    rw [add_mul, one_mul]
    exact add_le_add h1 hy
  calc
    _ ≤ ((1 + a⁻¹) * Real.exp (a * ‖y‖ ^ 2)) ^ k * Real.exp (-c * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)
    _ = (1 + a⁻¹) ^ k * Real.exp (((k : ℝ) * a - c) * ‖y‖ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      gcongr
      nlinarith only [hak, sq_nonneg ‖y‖,
        mul_nonneg (show 0 ≤ c / 2 - (k : ℝ) * a by linarith) (sq_nonneg ‖y‖)]

/-- A measurable function below a Gaussian envelope has a finite integral. -/
theorem integrable_of_radial_bound {f : Space n → ℝ} (hf : AEStronglyMeasurable f volume)
    {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ)
    (h : ∀ y, |f y| ≤ C * ((1 + ‖y‖ ^ 2) ^ k * Real.exp (-c * ‖y‖ ^ 2))) :
    Integrable f volume := by
  apply ((integrable_radial_poly (n := n) c hc k).const_mul C).mono' hf
  exact Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using h y

theorem abs_componentScore_le (H : CovMatrix n) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ i j, |H⁻¹ i j| ≤ M) (y : Space n) (i : Fin n) :
    |componentScore H y i| ≤ (n : ℝ) * M * ‖y‖ := by
  unfold componentScore
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ j : Fin n, |H⁻¹ i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, M * ‖y‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hH i j)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j)
        (abs_nonneg _) hM
    _ = _ := by simp [mul_assoc]

theorem abs_score_le_of_components {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (y : Space n) (i : Fin n) {M : ℝ}
    (hM : ∀ ω, |componentScore H (y - X ω) i| ≤ M) :
    |score p X H y i| ≤ M := by
  have hf := mixtureDensity_pos X hH hp hp1 y
  rw [score, pdfGrad, neg_neg, abs_div, abs_of_pos hf, div_le_iff₀ hf]
  calc
    _ ≤ ∑ ω, |p ω * gaussianDensity H (y - X ω) * componentScore H (y - X ω) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (p ω * gaussianDensity H (y - X ω)) * M := Finset.sum_le_sum fun ω _ => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)]
      exact mul_le_mul_of_nonneg_left (hM ω) (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)
    _ = _ := by rw [mixtureDensity, ← Finset.sum_mul, mul_comm]

theorem abs_pdfHessian_le_of_components {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (y : Space n) (i j : Fin n)
    {M : ℝ}
    (hM : ∀ ω, |componentScore H (y - X ω) i * componentScore H (y - X ω) j - H⁻¹ i j| ≤ M) :
    |pdfHessian p X H y i j| ≤ mixtureDensity p X H y * M := by
  unfold pdfHessian
  calc
    _ ≤ ∑ ω, |p ω * gaussianDensity H (y - X ω) *
        (componentScore H (y - X ω) i * componentScore H (y - X ω) j - H⁻¹ i j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, (p ω * gaussianDensity H (y - X ω)) * M := Finset.sum_le_sum fun ω _ => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)]
      exact mul_le_mul_of_nonneg_left (hM ω) (mul_nonneg (hp ω) (gaussianDensity_pos hH _).le)
    _ = _ := by rw [mixtureDensity, ← Finset.sum_mul]

theorem exists_abs_score_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y i, |score p X H y i| ≤ C * (1 + ‖y‖) := by
  let M := 1 + ∑ i : Fin n, ∑ j : Fin n, |H⁻¹ i j|
  let R := 1 + ∑ ω, ‖X ω‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : ∀ ω, ‖X ω‖ ≤ R := by
    intro ω
    have h := Finset.single_le_sum (f := fun ω => ‖X ω‖)
      (fun z _ => norm_nonneg (X z)) (Finset.mem_univ ω)
    dsimp [R]
    linarith
  have hmat : ∀ i j, |H⁻¹ i j| ≤ M := by
    intro i j
    have h := Finset.single_le_sum (f := fun k : Fin n => |H⁻¹ i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h' := Finset.single_le_sum (f := fun k : Fin n => ∑ l : Fin n, |H⁻¹ k l|)
      (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  refine ⟨(1 + (n : ℝ) * M) * (1 + R), by positivity, ?_⟩
  intro y i
  apply abs_score_le_of_components X hH hp hp1
  intro ω
  have hcenter := (norm_sub_le y (X ω)).trans (add_le_add (le_refl ‖y‖) (hMR ω))
  have he : ‖y‖ + R ≤ (1 + R) * (1 + ‖y‖) := by
    nlinarith only [mul_nonneg hR.le (norm_nonneg y)]
  calc
    _ ≤ (n : ℝ) * M * ‖y - X ω‖ := abs_componentScore_le H hM.le hmat _ _
    _ ≤ (↑n * M) * ((1 + R) * (1 + ‖y‖)) :=
      mul_le_mul_of_nonneg_left (hcenter.trans he) (by positivity)
    _ ≤ (1 + (n : ℝ) * M) * ((1 + R) * (1 + ‖y‖)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem abs_componentScore_shift_le (H : CovMatrix n) {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hH : ∀ i j, |H⁻¹ i j| ≤ M) {x : Space n} (hx : ‖x‖ ≤ R) (y : Space n) (i : Fin n) :
    |componentScore H (y - x) i| ≤ ((n : ℝ) * M * (1 + R)) * (1 + ‖y‖) := by
  have he : ‖y‖ + R ≤ (1 + R) * (1 + ‖y‖) := by
    nlinarith only [mul_nonneg hR (norm_nonneg y)]
  calc
    _ ≤ (n : ℝ) * M * ‖y - x‖ := abs_componentScore_le H hM hH _ _
    _ ≤ (n : ℝ) * M * ((1 + R) * (1 + ‖y‖)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans ((add_le_add (le_refl ‖y‖) hx).trans he))
        (by positivity)
    _ = _ := by ring

/-- The Hessian of a common-noise mixture is bounded by the density times
a quadratic polynomial. The constants are uniform over precision entry bounds. -/
theorem abs_pdfHessian_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hP : ∀ i j, |H⁻¹ i j| ≤ M)
    (hX : ∀ ω, ‖X ω‖ ≤ R) (y : Space n) (i j : Fin n) :
    |pdfHessian p X H y i j| ≤ mixtureDensity p X H y *
      ((2 * ((n : ℝ) * M * (1 + R)) ^ 2 + M) * (1 + ‖y‖ ^ 2)) := by
  apply abs_pdfHessian_le_of_components X hH hp
  intro ω
  let C := (n : ℝ) * M * (1 + R)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hi := abs_componentScore_shift_le H hM hR hP (hX ω) y i
  have hj := abs_componentScore_shift_le H hM hR hP (hX ω) y j
  have hs : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖y‖ - 1)]
  calc
    _ ≤ |componentScore H (y - X ω) i * componentScore H (y - X ω) j| + |H⁻¹ i j| :=
      abs_sub _ _
    _ ≤ (C * (1 + ‖y‖)) * (C * (1 + ‖y‖)) + M := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hi hj (abs_nonneg _) (by positivity)) (hP i j)
    _ = C ^ 2 * (1 + ‖y‖) ^ 2 + M := by ring
    _ ≤ C ^ 2 * (2 * (1 + ‖y‖ ^ 2)) + M :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) le_rfl
    _ ≤ (2 * C ^ 2 + M) * (1 + ‖y‖ ^ 2) := by
      nlinarith only [mul_nonneg hM (sq_nonneg ‖y‖)]

theorem exists_abs_pdfHessian_le {p : Ω → ℝ} (X : Ω → Space n) {H : CovMatrix n}
    (hH : H.PosDef) (hp : ∀ ω, 0 ≤ p ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ y i j, |pdfHessian p X H y i j| ≤
      mixtureDensity p X H y * (C * (1 + ‖y‖ ^ 2)) := by
  let M := 1 + ∑ i : Fin n, ∑ j : Fin n, |H⁻¹ i j|
  let R := 1 + ∑ ω, ‖X ω‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : ∀ ω, ‖X ω‖ ≤ R := by
    intro ω
    have h := Finset.single_le_sum (f := fun ω => ‖X ω‖)
      (fun z _ => norm_nonneg (X z)) (Finset.mem_univ ω)
    dsimp [R]
    linarith
  have hmat : ∀ i j, |H⁻¹ i j| ≤ M := by
    intro i j
    have h := Finset.single_le_sum (f := fun k : Fin n => |H⁻¹ i k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h' := Finset.single_le_sum (f := fun k : Fin n => ∑ l : Fin n, |H⁻¹ k l|)
      (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  exact ⟨_, by positivity, abs_pdfHessian_le X hH hp hM.le hR.le hmat hMR⟩

end Networks.HeatFlow
