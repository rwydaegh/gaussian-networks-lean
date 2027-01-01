import Capacity.GaussianEnergy
import Letters.OutputDivergence
import Mathlib.MeasureTheory.Function.L2Space

/-! Covariance tests controlled by the quadratic cost of a coupling. -/

noncomputable section

namespace Capacity.Channel

open Matrix MeasureTheory ProbabilityTheory Letters.Channel Filter
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X Y G : Ω → Space n}
set_option maxHeartbeats 600000

local notation "op" => toEuclideanCLM (𝕜 := ℝ) (n := Fin n)

theorem memLp_coordinate (hX : MemLp X 2 μ) (i : Fin n) :
    MemLp (fun ω => X ω i) 2 μ :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin n => ℝ) i).comp_memLp' hX

private theorem coordinate_mean_zero [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hMean : ∫ ω, X ω ∂μ = 0)
    (i : Fin n) : ∫ ω, X ω i ∂μ = 0 := by
  let L := PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin n => ℝ) i
  change ∫ ω, L (X ω) ∂μ = 0
  rw [L.integral_comp_comm (hX.integrable (by norm_num)), hMean, map_zero]

private theorem covariance_eq_secondMoment [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hMean : ∀ i, ∫ ω, X ω i ∂μ = 0) (i j : Fin n) :
    cov[fun ω => X ω i, fun ω => X ω j; μ] = ∫ ω, X ω i * X ω j ∂μ := by
  rw [covariance_eq_sub (memLp_coordinate hX i) (memLp_coordinate hX j), hMean i, zero_mul,
    sub_zero]
  rfl

private theorem integral_quad_eq_trace [IsProbabilityMeasure μ]
    (hX : MemLp X 2 μ) (hMean : ∀ i, ∫ ω, X ω i ∂μ = 0)
    {C : Matrix (Fin n) (Fin n) ℝ}
    (hCov : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; μ] = C i j)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, ⟪X ω, (op B) (X ω)⟫ ∂μ = (B * C).trace := by
  have hInt (i j : Fin n) : Integrable (fun ω => B i j * (X ω j * X ω i)) μ :=
    ((memLp_coordinate hX j).integrable_mul (memLp_coordinate hX i)).const_mul _
  calc
    ∫ ω, ⟪X ω, (op B) (X ω)⟫ ∂μ =
        ∫ ω, ∑ i, ∑ j, B i j * (X ω j * X ω i) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [inner_toEuclideanCLM, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = (B * C).trace := by
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun j _ => hInt i j]
      simp only [trace, diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => hInt i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, ← covariance_eq_secondMoment hX hMean j i, hCov j i]

private theorem inner_op_bound (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1) (x y : Space n) :
    |⟪x, (op B) y⟫| ≤ ‖x‖ * ‖y‖ := by
  have h := (op B).le_opNorm y
  rw [l2_opNorm_toEuclideanCLM] at h
  have hy : ‖(op B) y‖ ≤ ‖y‖ := by
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg y))
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))

private theorem integral_inner_op_bound (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |∫ ω, ⟪X ω, (op B) (Y ω)⟫ ∂μ| ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  calc
    |∫ ω, ⟪X ω, (op B) (Y ω)⟫ ∂μ| ≤
        ∫ ω, |⟪X ω, (op B) (Y ω)⟫| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) fun ω => ⟪X ω, (op B) (Y ω)⟫)
    _ ≤ ∫ ω, ‖X ω‖ * ‖Y ω‖ ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hX.norm.integrable_mul hY.norm) (Eventually.of_forall fun _ => inner_op_bound B hB _ _)
    _ ≤ _ := by
      have hh := integral_mul_norm_le_Lp_mul_Lq (f := X) (g := Y) Real.HolderConjugate.two_two
        (by simpa using hX) (by simpa using hY)
      simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hh

private theorem integrable_inner_op (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω => ⟪X ω, (op B) (Y ω)⟫) μ := by
  refine (hX.norm.integrable_mul hY.norm).mono' ?_ ?_
  · exact hX.aestronglyMeasurable.inner (((op B).comp_memLp' hY).aestronglyMeasurable)
  · exact Eventually.of_forall fun ω => inner_op_bound B hB (X ω) (Y ω)

/-- A contraction tests the covariance difference with error bounded by the quadratic transport
cost and the second moment of the reference variable. -/
theorem covariance_trace_le_of_secondMoments [IsProbabilityMeasure μ]
    (hY : MemLp Y 2 μ) (hG : MemLp G 2 μ)
    (hMeanY : ∀ i, ∫ ω, Y ω i ∂μ = 0) (hMeanG : ∀ i, ∫ ω, G ω i ∂μ = 0)
    {CY CG : Matrix (Fin n) (Fin n) ℝ}
    (hCovY : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = CY i j)
    (hCovG : ∀ i j, cov[fun ω => G ω i, fun ω => G ω j; μ] = CG i j)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1) :
    |(B * (CY - CG)).trace| ≤ (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) +
      2 * Real.sqrt (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) * Real.sqrt CG.trace := by
  let Z := Y - G
  have hZ : MemLp Z 2 μ := hY.sub hG
  let A := (op B)
  have hEnergy : ∫ ω, ‖G ω‖ ^ 2 ∂μ = CG.trace := by
    simpa [real_inner_self_eq_norm_sq] using
      integral_quad_eq_trace hG hMeanG hCovG (1 : Matrix (Fin n) (Fin n) ℝ)
  have heq : ∀ ω, ⟪Y ω, A (Y ω)⟫ - ⟪G ω, A (G ω)⟫ =
      ⟪Z ω, A (Z ω)⟫ + ⟪Z ω, A (G ω)⟫ + ⟪G ω, A (Z ω)⟫ := by
    intro ω
    have h : Y ω = Z ω + G ω := by simp [Z]
    rw [h, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  rw [Matrix.mul_sub, trace_sub, ← integral_quad_eq_trace hY hMeanY hCovY B,
    ← integral_quad_eq_trace hG hMeanG hCovG B]
  rw [← integral_sub (integrable_inner_op B hB hY hY) (integrable_inner_op B hB hG hG)]
  change |∫ ω, ⟪Y ω, A (Y ω)⟫ - ⟪G ω, A (G ω)⟫ ∂μ| ≤ _
  rw [show (fun ω => ⟪Y ω, A (Y ω)⟫ - ⟪G ω, A (G ω)⟫) =
    (fun ω => ⟪Z ω, A (Z ω)⟫ + ⟪Z ω, A (G ω)⟫ + ⟪G ω, A (Z ω)⟫) from funext heq]
  have hZZ := integral_inner_op_bound B hB hZ hZ
  have hZG := integral_inner_op_bound B hB hZ hG
  have hGZ := integral_inner_op_bound B hB hG hZ
  have hZnn : 0 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← sq, Real.sq_sqrt hZnn] at hZZ
  rw [hEnergy] at hZG hGZ
  have hSum := integral_add ((integrable_inner_op B hB hZ hZ).add
    (integrable_inner_op B hB hZ hG)) (integrable_inner_op B hB hG hZ)
  simp only [Pi.add_apply] at hSum
  dsimp only [A]
  rw [hSum, integral_add (integrable_inner_op B hB hZ hZ) (integrable_inner_op B hB hZ hG)]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  change _ ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) +
    2 * Real.sqrt (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * Real.sqrt CG.trace
  calc
    _ ≤ _ := add_le_add (add_le_add hZZ hZG) hGZ
    _ = _ := by ring

/-- Covariance discrepancy from a coupling to a centered variance-two reference. -/
theorem covariance_trace_le_of_coupling [IsProbabilityMeasure μ]
    (hY : MemLp Y 2 μ) (hG : MemLp G 2 μ)
    (hMeanY : ∀ i, ∫ ω, Y ω i ∂μ = 0) (hMeanG : ∀ i, ∫ ω, G ω i ∂μ = 0)
    {T S : Matrix (Fin n) (Fin n) ℝ} {D : ℝ}
    (hCovY : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = (T + S + 1) i j)
    (hCovG : ∀ i j, cov[fun ω => G ω i, fun ω => G ω j; μ] =
      ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
    (hCost : (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) ≤ 2 * D)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1) :
    |(B * (T + S - 1)).trace| ≤ 4 * Real.sqrt ((n : ℝ) * D) + 2 * D := by
  have h := covariance_trace_le_of_secondMoments hY hG hMeanY hMeanG hCovY hCovG B hB
  have hsub : T + S + 1 - (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = T + S - 1 := by
    rw [two_smul]
    abel
  rw [hsub, trace_smul, trace_one] at h
  calc
    _ ≤ (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) +
        2 * Real.sqrt (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) * Real.sqrt (2 * n) := by
      simpa using h
    _ ≤ 2 * D + 2 * Real.sqrt (2 * D) * Real.sqrt (2 * n) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        congrArg (fun x : ℝ => x * Real.sqrt D * Real.sqrt (n : ℝ))
          (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))]

/-- Dual covariance bound for a centered observation coupled to the variance-two Gaussian. -/
theorem covariance_trace_le_of_gaussian_coupling [IsProbabilityMeasure μ]
    (hY : MemLp Y 2 μ) (hMeanY : ∫ ω, Y ω ∂μ = 0)
    (hG : HasLaw G (multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    {T S : Matrix (Fin n) (Fin n) ℝ} {D : ℝ}
    (hCovY : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = (T + S + 1) i j)
    (hCost : (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) ≤ 2 * D)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1) :
    |(B * (T + S - 1)).trace| ≤ 4 * Real.sqrt ((n : ℝ) * D) + 2 * D := by
  let C : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • 1
  have hC : C.PosSemidef := (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).smul (show (0 : ℝ) ≤ 2 by norm_num)
  have hG2 : MemLp G 2 μ := hG.memLp IsGaussian.memLp_two_id
  have hG0 : ∫ ω, G ω ∂μ = 0 := hG.integral_eq.trans (integral_id_multivariateGaussian (μ := (0 : Space n)) (S := C))
  have hCovG (i j : Fin n) : cov[fun ω => G ω i, fun ω => G ω j; μ] = C i j :=
    (hG.covariance_fun_comp (f := fun x => x i) (g := fun x => x j)
      (by fun_prop) (by fun_prop)).trans
      (covariance_eval_multivariateGaussian hC i j)
  exact covariance_trace_le_of_coupling hY hG2 (coordinate_mean_zero hY hMeanY)
    (coordinate_mean_zero hG2 hG0)
    hCovY hCovG hCost B hB

/-- The covariance trace has an affine bound in the dimension and the transport budget. -/
theorem covariance_mass_le_of_gaussian_coupling [IsProbabilityMeasure μ]
    (hY : MemLp Y 2 μ) (hMeanY : ∫ ω, Y ω ∂μ = 0)
    (hG : HasLaw G (multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    {T S : Matrix (Fin n) (Fin n) ℝ} {D : ℝ}
    (hCovY : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; μ] = (T + S + 1) i j)
    (hCost : (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) ≤ 2 * D) :
    (T + S).trace ≤ 3 * n + 4 * D := by
  have hOne : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h := covariance_trace_le_of_gaussian_coupling hY hMeanY hG hCovY hCost 1 hOne
  rw [one_mul, trace_sub, trace_one, Fintype.card_fin] at h
  have hUpper := (le_abs_self _).trans h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hD : 0 ≤ D := by
    have := (integral_nonneg (μ := μ) fun ω => sq_nonneg ‖Y ω - G ω‖).trans hCost
    linarith
  rw [Real.sqrt_mul hn] at hUpper
  have hSqrt : 4 * Real.sqrt (n : ℝ) * Real.sqrt D ≤ 2 * n + 2 * D := by
    nlinarith only [Real.sq_sqrt hn, Real.sq_sqrt hD,
      sq_nonneg (Real.sqrt (n : ℝ) - Real.sqrt D)]
  linarith only [hUpper, hSqrt]

/-- The uncentered second-moment matrix of a channel input. -/
def secondMoment (x : Input n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, x.X ω i * x.X ω j ∂x.μ

theorem input_memLp (x : Input n) : MemLp x.X 2 x.μ :=
  (memLp_two_iff_integrable_sq_norm x.measurable_X.aestronglyMeasurable).mpr x.energy

theorem covariance_eq_input_secondMoment (x : Input n) (hMean : ∫ ω, x.X ω ∂x.μ = 0)
    (i j : Fin n) :
    cov[fun ω => x.X ω i, fun ω => x.X ω j; x.μ] = secondMoment x i j :=
  covariance_eq_secondMoment (input_memLp x) (coordinate_mean_zero (input_memLp x) hMean) i j

theorem trace_secondMoment (x : Input n) :
    (secondMoment x).trace = ∫ ω, ‖x.X ω‖ ^ 2 ∂x.μ := by
  simp only [secondMoment, trace, diag_apply, of_apply, EuclideanSpace.real_norm_sq_eq]
  have hInt (i : Fin n) : Integrable (fun ω => (x.X ω i) ^ 2) x.μ :=
    (memLp_coordinate (input_memLp x) i).integrable_sq
  rw [integral_finsetSum Finset.univ fun i _ => hInt i]
  simp only [sq]

theorem secondMoment_posSemidef (x : Input n) : (secondMoment x).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · show (secondMoment x)ᴴ = secondMoment x
    ext i j
    simp [secondMoment, mul_comm]
  · intro u
    have hInt (i j : Fin n) : Integrable (fun ω => u i * u j * (x.X ω i * x.X ω j)) x.μ :=
      ((memLp_coordinate (input_memLp x) i).integrable_mul
        (memLp_coordinate (input_memLp x) j)).const_mul _
    have hQuad : star u ⬝ᵥ secondMoment x *ᵥ u =
        ∫ ω, (∑ i, u i * x.X ω i) ^ 2 ∂x.μ := by
      simp only [dotProduct, mulVec, secondMoment, of_apply, Pi.star_apply, star_trivial, sq,
        Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun j _ =>
        by convert hInt i j using 1; ext ω; ring]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => by convert hInt i j using 1; ext ω; ring]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (fun ω => u j * x.X ω j * (u i * x.X ω i)) =
        (fun ω => (u i * u j) * (x.X ω i * x.X ω j)) by ext ω; ring, integral_const_mul]
      ring
    rw [hQuad]
    exact integral_nonneg fun _ => sq_nonneg _

theorem covariance_add_prod {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f f' : Ω → ℝ} {g g' : Θ → ℝ}
    (hf : MemLp f 2 μ) (hf' : MemLp f' 2 μ) (hg : MemLp g 2 ν) (hg' : MemLp g' 2 ν) :
    cov[fun p => f p.1 + g p.2, fun p => f' p.1 + g' p.2; μ.prod ν] =
      cov[f, f'; μ] + cov[g, g'; ν] := by
  change cov[(fun p : Ω × Θ => f p.1) + (fun p : Ω × Θ => g p.2),
    (fun p : Ω × Θ => f' p.1) + (fun p : Ω × Θ => g' p.2); μ.prod ν] = _
  rw [covariance_add_left (hf.comp_fst ν) (hg.comp_snd μ)
      ((hf'.comp_fst ν).add (hg'.comp_snd μ)),
    covariance_add_right (hf.comp_fst ν) (hf'.comp_fst ν) (hg'.comp_snd μ),
    covariance_add_right (hg.comp_snd μ) (hf'.comp_fst ν) (hg'.comp_snd μ),
    covariance_fst_snd_prod hf hg', covariance_comm (fun p : Ω × Θ => g p.2) (fun p : Ω × Θ => f' p.1),
    covariance_fst_snd_prod hf' hg]
  rw [(measurePreserving_fst (μ := μ) (ν := ν)).hasLaw.covariance_fun_comp hf.aemeasurable hf'.aemeasurable,
    (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw.covariance_fun_comp hg.aemeasurable hg'.aemeasurable,
    add_zero, zero_add]

/-- The output of two centered inputs and independent standard noise has zero mean and covariance
equal to the sum of the input covariance matrices plus identity. -/
theorem output_law_moments (x y : Input n)
    (hx : ∫ ω, x.X ω ∂x.μ = 0) (hy : ∫ ω, y.X ω ∂y.μ = 0) :
    let ρ := Letters.OutputDivergence.law 1 x y
    MemLp (id : Space n → Space n) 2 ρ ∧ (∫ z, z ∂ρ) = 0 ∧
      ∀ i j, cov[fun z => z i, fun z => z j; ρ] = (secondMoment x + secondMoment y + 1) i j := by
  let γ := stdGaussian (Space n)
  let F : x.Ω × y.Ω → Space n := fun p => x.X p.1 + y.X p.2
  let H : (x.Ω × y.Ω) × Space n → Space n := fun p => F p.1 + p.2
  have hF : MemLp F 2 (x.μ.prod y.μ) := ((input_memLp x).comp_fst y.μ).add ((input_memLp y).comp_snd x.μ)
  have hγ : MemLp (fun z : Space n => z) 2 γ := IsGaussian.memLp_two_id
  have hH : MemLp H 2 ((x.μ.prod y.μ).prod γ) := (hF.comp_fst γ).add (hγ.comp_snd (x.μ.prod y.μ))
  have hmF : Measurable F :=
    (x.measurable_X.comp measurable_fst).add (y.measurable_X.comp measurable_snd)
  have hm : Measurable H := (hmF.comp measurable_fst).add measurable_snd
  have hLaw : HasLaw H (Letters.OutputDivergence.law 1 x y) ((x.μ.prod y.μ).prod γ) := {
    aemeasurable := hm.aemeasurable
    map_eq := by simp [Letters.OutputDivergence.law, H, F, γ] }
  have hF0 : ∫ p, F p ∂x.μ.prod y.μ = 0 := by
    unfold F
    rw [integral_add (((input_memLp x).integrable (by norm_num)).comp_fst y.μ)
      (((input_memLp y).integrable (by norm_num)).comp_snd x.μ),
      integral_fun_fst, integral_fun_snd, hx, hy]
    simp
  have hH0 : ∫ p, H p ∂(x.μ.prod y.μ).prod γ = 0 := by
    unfold H
    rw [integral_add ((hF.integrable (by norm_num)).comp_fst γ)
      ((hγ.integrable (by norm_num)).comp_snd (x.μ.prod y.μ)),
      integral_fun_fst, integral_fun_snd (fun z : Space n => z), hF0]
    simp [γ]
  refine ⟨?_, hLaw.integral_eq.symm.trans hH0, ?_⟩
  · rw [← hLaw.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr hH
  · intro i j
    rw [← hLaw.covariance_fun_comp (f := fun z => z i) (g := fun z => z j) (by fun_prop) (by fun_prop)]
    change cov[fun p => F p.1 i + p.2 i, fun p => F p.1 j + p.2 j;
      (x.μ.prod y.μ).prod γ] = _
    rw [covariance_add_prod (memLp_coordinate hF i) (memLp_coordinate hF j)
      (memLp_coordinate hγ i) (memLp_coordinate hγ j)]
    change cov[fun p => x.X p.1 i + y.X p.2 i, fun p => x.X p.1 j + y.X p.2 j; x.μ.prod y.μ] +
      cov[fun z => z i, fun z => z j; γ] = _
    rw [covariance_add_prod (memLp_coordinate (input_memLp x) i) (memLp_coordinate (input_memLp x) j)
      (memLp_coordinate (input_memLp y) i) (memLp_coordinate (input_memLp y) j),
      covariance_eq_input_secondMoment x hx, covariance_eq_input_secondMoment y hy]
    dsimp only [γ]
    rw [← multivariateGaussian_zero_one, covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    rfl

/-- Dual covariance bound for a channel output law coupled to the variance-two Gaussian. -/
theorem covariance_trace_le_of_output_gaussian_coupling [IsProbabilityMeasure μ]
    (x y : Input n) (hx : ∫ ω, x.X ω ∂x.μ = 0) (hy : ∫ ω, y.X ω ∂y.μ = 0)
    (hY : HasLaw Y (Letters.OutputDivergence.law 1 x y) μ)
    (hG : HasLaw G (multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    {D : ℝ} (hCost : (∫ ω, ‖Y ω - G ω‖ ^ 2 ∂μ) ≤ 2 * D)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : ‖B‖ ≤ 1) :
    |(B * (secondMoment x + secondMoment y - 1)).trace| ≤ 4 * Real.sqrt ((n : ℝ) * D) + 2 * D := by
  obtain ⟨hLp, hMean, hCov⟩ := output_law_moments x y hx hy
  exact covariance_trace_le_of_gaussian_coupling (hY.memLp hLp) (hY.integral_eq.trans hMean) hG
    (fun i j => (hY.covariance_fun_comp (f := fun z => z i) (g := fun z => z j)
      (by fun_prop) (by fun_prop)).trans (hCov i j))
    hCost B hB

end Capacity.Channel
