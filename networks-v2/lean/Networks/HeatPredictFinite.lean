import Letters.Channel
import Networks.HeatPosteriorTilt

/-! Conditional means and weighted second moments for finite laws. -/

noncomputable section

open scoped BigOperators Classical
open Letters.Channel

namespace Networks.Heat

open Posterior HeatPosterior

variable {Ω U W E : Type*} [Fintype Ω]

section Norm

variable [SeminormedAddCommGroup E]

/-- The weighted (L^2) seminorm on the atoms of a finite law. -/
def weightedL2 (p : Ω → ℝ) (f : Ω → E) : ℝ :=
  Real.sqrt (∑ ω, p ω * ‖f ω‖ ^ 2)

theorem weightedL2_nonneg (p : Ω → ℝ) (f : Ω → E) : 0 ≤ weightedL2 p f :=
  Real.sqrt_nonneg _

@[simp] theorem weightedL2_zero (p : Ω → ℝ) : weightedL2 p (fun _ => (0 : E)) = 0 := by
  simp [weightedL2]

theorem weightedL2_sq {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → E) :
    weightedL2 p f ^ 2 = ∑ ω, p ω * ‖f ω‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _))

/-- The weighted norm depends only on the values at positive-mass atoms. -/
theorem weightedL2_congr {p : Ω → ℝ} {f g : Ω → E}
    (h : ∀ ω, p ω ≠ 0 → f ω = g ω) : weightedL2 p f = weightedL2 p g := by
  unfold weightedL2
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : p ω = 0 <;> simp [hω, h]

theorem weightedL2_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {f g : Ω → E}
    (h : ∀ ω, ‖f ω‖ ≤ ‖g ω‖) : weightedL2 p f ≤ weightedL2 p g := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h ω)) (hp ω)

end Norm

section Vector

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite conditional mean is set to zero on a class of mass zero. -/
def meanGiven (p : Ω → ℝ) (J : Ω → U) (f : Ω → E) (j : U) : E :=
  (marginal J p j)⁻¹ • ∑ ω, if J ω = j then p ω • f ω else 0

theorem meanGiven_add (p : Ω → ℝ) (J : Ω → U) (f g : Ω → E) (j : U) :
    meanGiven p J (fun ω => f ω + g ω) j =
      meanGiven p J f j + meanGiven p J g j := by
  unfold meanGiven
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : J ω = j <;> simp [h, smul_add]

theorem meanGiven_smul (p : Ω → ℝ) (J : Ω → U) (a : ℝ) (f : Ω → E) (j : U) :
    meanGiven p J (fun ω => a • f ω) j = a • meanGiven p J f j := by
  unfold meanGiven
  rw [← smul_comm ((marginal J p j)⁻¹) a]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : J ω = j <;> simp [h, smul_comm (p ω) a]

@[simp] theorem meanGiven_zero (p : Ω → ℝ) (J : Ω → U) (j : U) :
    meanGiven p J (fun _ => (0 : E)) j = 0 := by
  simp [meanGiven]

theorem meanGiven_sum {ι : Type*} (p : Ω → ℝ) (J : Ω → U) (s : Finset ι)
    (f : ι → Ω → E) (j : U) :
    meanGiven p J (fun ω => ∑ i ∈ s, f i ω) j =
      ∑ i ∈ s, meanGiven p J (f i) j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi, meanGiven_add, ih]

theorem meanGiven_congr {p : Ω → ℝ} (J : Ω → U) {f g : Ω → E}
    (h : ∀ ω, p ω ≠ 0 → f ω = g ω) (j : U) :
    meanGiven p J f j = meanGiven p J g j := by
  unfold meanGiven
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : p ω = 0 <;> simp [hω, h]

theorem meanGiven_comp (p : Ω → ℝ) (J : Ω → U) (f : U → E) {j : U}
    (hj : marginal J p j ≠ 0) : meanGiven p J (f ∘ J) j = f j := by
  have hsum : (∑ ω, if J ω = j then p ω • (f ∘ J) ω else 0) =
      marginal J p j • f j := by
    rw [marginal, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : J ω = j <;> simp [h]
  rw [meanGiven, hsum, smul_smul, inv_mul_cancel₀ hj, one_smul]

theorem marginal_ne_zero_of_weight_ne_zero {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (J : Ω → U) {ω : Ω} (hω : p ω ≠ 0) : marginal J p (J ω) ≠ 0 := by
  intro h
  exact hω (eq_zero_of_marginal_eq_zero hp h rfl)

theorem marginal_smul_meanGiven {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (J : Ω → U) (f : Ω → E) (j : U) :
    marginal J p j • meanGiven p J f j = ∑ ω, if J ω = j then p ω • f ω else 0 := by
  unfold meanGiven
  by_cases hj : marginal J p j = 0
  · rw [hj, zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro ω _
    by_cases hω : J ω = j <;> simp [hω, eq_zero_of_marginal_eq_zero hp hj]
  · rw [smul_smul, mul_inv_cancel₀ hj, one_smul]

theorem sum_smul_meanGiven [Fintype U] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (J : Ω → U) (f : Ω → E) :
    ∑ ω, p ω • meanGiven p J f (J ω) = ∑ ω, p ω • f ω := by
  calc
    _ = ∑ j, marginal J p j • meanGiven p J f j := by
      simp only [marginal, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      simp only [marginal_smul_meanGiven hp]
      rw [Finset.sum_comm]
      simp

/-- The conditional mean with respect to a coarser label is the same
after first averaging with respect to the finer label. -/
theorem meanGiven_tower [Fintype U] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (J : Ω → U) (k : U → W) (f : Ω → E) (z : W) :
    meanGiven p (k ∘ J) (meanGiven p J f ∘ J) z =
      meanGiven p (k ∘ J) f z := by
  let g : U → E := fun j => if k j = z then meanGiven p J f j else 0
  have regroup (g : U → E) :
      ∑ ω, p ω • g (J ω) = ∑ j, marginal J p j • g j := by
    simp only [marginal, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  change (marginal (k ∘ J) p z)⁻¹ •
      (∑ ω, if k (J ω) = z then p ω • meanGiven p J f (J ω) else 0) =
    (marginal (k ∘ J) p z)⁻¹ • (∑ ω, if k (J ω) = z then p ω • f ω else 0)
  congr 1
  calc
    _ = ∑ ω, p ω • g (J ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      simp [g, smul_ite]
    _ = ∑ j, marginal J p j • g j := regroup g
    _ = ∑ j, if k j = z then ∑ ω, if J ω = j then p ω • f ω else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, smul_ite, smul_zero, marginal_smul_meanGiven hp]
    _ = _ := by
      simp only [Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      calc
        _ = ∑ j : U, if J ω = j then
            (if k (J ω) = z then p ω • f ω else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : J ω = j <;> simp [hj]
        _ = _ := by simp

private theorem norm_toLp_sqrt_weight {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → E) :
    ‖(WithLp.toLp 2 (fun ω => Real.sqrt (p ω) • f ω) : PiLp 2 (fun _ : Ω => E))‖ =
      weightedL2 p f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (weightedL2_nonneg p f)).mp
  rw [PiLp.norm_sq_eq_of_L2, weightedL2_sq hp]
  change (∑ ω, ‖Real.sqrt (p ω) • f ω‖ ^ 2) = _
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hp _)]

theorem weightedL2_add {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f g : Ω → E) :
    weightedL2 p (fun ω => f ω + g ω) ≤ weightedL2 p f + weightedL2 p g := by
  rw [← norm_toLp_sqrt_weight hp, ← norm_toLp_sqrt_weight hp, ← norm_toLp_sqrt_weight hp]
  simpa only [← WithLp.toLp_add, Pi.add_def, ← smul_add] using norm_add_le
    (WithLp.toLp 2 (fun ω => Real.sqrt (p ω) • f ω) : PiLp 2 (fun _ : Ω => E))
    (WithLp.toLp 2 (fun ω => Real.sqrt (p ω) • g ω) : PiLp 2 (fun _ : Ω => E))

theorem weightedL2_smul {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (a : ℝ) (f : Ω → E) :
    weightedL2 p (fun ω => a • f ω) = |a| * weightedL2 p f := by
  apply (sq_eq_sq₀ (weightedL2_nonneg p _) (mul_nonneg (abs_nonneg _) (weightedL2_nonneg p f))).mp
  rw [weightedL2_sq hp, mul_pow, weightedL2_sq hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  ring

theorem weightedL2_sum {ι : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (s : Finset ι) (f : ι → Ω → E) :
    weightedL2 p (fun ω => ∑ i ∈ s, f i ω) ≤ ∑ i ∈ s, weightedL2 p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (weightedL2_add hp _ _).trans (add_le_add_right ih _)

end Vector

section Coordinates

variable {n : ℕ}

theorem meanGiven_apply (p : Ω → ℝ) (J : Ω → U) (f : Ω → Space n) (j : U) (i : Fin n) :
    meanGiven p J f j i = scoreGiven p J (fun ω => f ω i) j := by
  simp only [meanGiven, scoreGiven, div_eq_mul_inv, PiLp.smul_apply, smul_eq_mul, mul_comm
    ((marginal J p j)⁻¹)]
  congr 1
  rw [WithLp.ofLp_sum, Finset.sum_apply, marginal]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : J ω = j <;> simp [h]

theorem weightedL2_sq_coords {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (f : Ω → Space n) :
    weightedL2 p f ^ 2 = ∑ i, ∑ ω, p ω * (f ω i) ^ 2 := by
  rw [weightedL2_sq hp]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_comm

/-- Coarsening the finite conditioning label can only reduce the second
moment of the conditional mean. -/
theorem weightedL2_meanGiven_comp_le [Fintype U] [Fintype W]
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (J : Ω → U) (k : U → W) (f : Ω → Space n) :
    weightedL2 p (fun ω => meanGiven p (k ∘ J) f (k (J ω))) ≤
      weightedL2 p (fun ω => meanGiven p J f (J ω)) := by
  apply (sq_le_sq₀ (weightedL2_nonneg p _) (weightedL2_nonneg p _)).mp
  simp only [weightedL2_sq_coords hp, meanGiven_apply]
  apply Finset.sum_le_sum
  intro i _
  simpa only [binaryAverage, marginal_sum_mul, Function.comp_apply] using
    sq_score_comp_le hp J k (fun ω => f ω i)

/-- Conditioning a vector on a finite label is a contraction. -/
theorem weightedL2_meanGiven_le [Fintype U] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (J : Ω → U) (f : Ω → Space n) :
    weightedL2 p (fun ω => meanGiven p J f (J ω)) ≤ weightedL2 p f := by
  have hid : weightedL2 p (fun ω => meanGiven p id f ω) = weightedL2 p f := by
    apply weightedL2_congr
    intro ω hω
    exact meanGiven_comp p id f (marginal_ne_zero_of_weight_ne_zero hp id hω)
  simpa only [Function.comp_id, id_eq, hid] using weightedL2_meanGiven_comp_le hp id J f

/-- Apply finite scalar maximal correlation to each coordinate. -/
theorem smallCorrelation_meanGiven [Fintype U] [Fintype W] {p : Ω → ℝ} {σ : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hσ : 0 ≤ σ) (observe : Ω → U) (rest : Ω → W)
    (hc : SmallCorrelation σ p observe rest) (f : U → Space n)
    (hf : ∑ ω, p ω • f (observe ω) = 0) :
    weightedL2 p (fun ω => meanGiven p rest (f ∘ observe) (rest ω)) ≤
      σ * weightedL2 p (f ∘ observe) := by
  apply (sq_le_sq₀ (weightedL2_nonneg p _) (mul_nonneg hσ (weightedL2_nonneg p _))).mp
  simp only [mul_pow, weightedL2_sq_coords hp, meanGiven_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hfi := congrArg (fun v : Space n => v i) hf
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hfi
  have hcenter : binaryAverage (marginal observe p) (fun u => f u i) = 0 := by
    simpa only [binaryAverage, marginal_sum_mul] using hfi
  have h := hc _ hcenter
  rw [← scoreGiven_joint p observe rest (fun u => f u i)] at h
  simpa only [binaryAverage, marginal_sum_mul, Function.comp_def, Finset.mul_sum] using h

end Coordinates

end Networks.Heat
