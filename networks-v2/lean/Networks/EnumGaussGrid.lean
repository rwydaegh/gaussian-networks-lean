import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A lower step function on a regular grid need only converge along each
sequence of cells containing a fixed point. Dominated convergence then gives
the standard Gaussian mass of a half-open interval.
-/

noncomputable section
namespace Networks.Enum.GaussGrid

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

def width (a b : ℝ) (k : ℕ) : ℝ := (b - a) / (k + 1 : ℝ)

def edge (a b : ℝ) (k i : ℕ) : ℝ := a + (i : ℝ) * width a b k

def cell (a b : ℝ) (k i : ℕ) : Set ℝ := Ico (edge a b k i) (edge a b k (i+1))

variable {a b : ℝ} {k i j : ℕ} {x : ℝ}

theorem edge_succ (a b : ℝ) (k i : ℕ) :
    edge a b k (i+1) = edge a b k i + width a b k := by
  simp only [edge, Nat.cast_add, Nat.cast_one]
  ring

private theorem edge_mono (hab : a ≤ b) (k : ℕ) : Monotone (edge a b k) :=
  fun _ _ hij => add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (div_nonneg (sub_nonneg.mpr hab)
      (by positivity))) _

private theorem edge_end (a b : ℝ) (k : ℕ) : edge a b k (k+1) = b := by
  rw [edge, width, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  ring

private theorem mem_whole (hab : a ≤ b) (hi : i ∈ Finset.range (k+1))
    (h : x ∈ cell a b k i) : x ∈ Ico a b := by
  have h₀ : a ≤ edge a b k i := by
    simpa [edge] using edge_mono hab k (Nat.zero_le i)
  have h₁ : edge a b k (i+1) ≤ b := by
    exact (edge_mono hab k (show i + 1 ≤ k + 1 from Finset.mem_range.mp hi)).trans_eq (edge_end a b k)
  exact ⟨h₀.trans h.1, h.2.trans_le h₁⟩

private theorem find_cell (k : ℕ) (hx : x ∈ Ico a b) :
    ∃ i ∈ Finset.range (k+1), x ∈ cell a b k i := by
  have h : ∀ n : ℕ, x < edge a b k n → ∃ i ∈ Finset.range n, x ∈ cell a b k i := by
    intro n
    induction n with
    | zero =>
      intro h
      exact False.elim ((not_lt_of_ge hx.1) (by simpa [edge] using h))
    | succ n ih =>
      intro h
      by_cases hl : x < edge a b k n
      · obtain ⟨i, hi, hmem⟩ := ih hl
        exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hmem⟩
      · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), le_of_not_gt hl, h⟩
  apply h
  rw [edge_end]
  exact hx.2

private theorem cell_unique (hab : a ≤ b) (hi : x ∈ cell a b k i)
    (hj : x ∈ cell a b k j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((not_lt_of_ge hj.1) (hi.2.trans_le (edge_mono hab k hij)))
  · exact hij
  · exact False.elim ((not_lt_of_ge hi.1) (hj.2.trans_le (edge_mono hab k hij)))

theorem tendsto_edges (a b : ℝ) (j : ℕ → ℕ) (hx : ∀ k, x ∈ cell a b k (j k)) :
    Tendsto (fun k => edge a b k (j k)) atTop (𝓝 x) ∧
    Tendsto (fun k => edge a b k (j k + 1)) atTop (𝓝 x) := by
  have hw : Tendsto (width a b) atTop (𝓝 0) := by
    unfold width
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)
  have h : Tendsto (fun k => edge a b k (j k)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k => x - width a b k) (h := fun _ => x)
      (by simpa using hw.const_sub x) tendsto_const_nhds ?_ (fun k => (hx k).1)
    intro k
    have hu := (hx k).2
    rw [edge_succ] at hu
    exact (sub_le_iff_le_add.mpr hu.le)
  exact ⟨h, by simpa [edge_succ] using h.add hw⟩

private def step (a b : ℝ) (h : ℕ → ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (cell a b k i).indicator (fun _ => h k i) x

private theorem step_at (hab : a ≤ b) (h : ℕ → ℕ → ℝ)
    (hi : i ∈ Finset.range (k+1)) (hmem : x ∈ cell a b k i) : step a b h k x = h k i := by
  unfold step
  rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hmem]
  exact fun _ _ hne => indicator_of_notMem (fun hj => hne (cell_unique hab hj hmem)) _

private theorem step_outside (hab : a ≤ b) (h : ℕ → ℕ → ℝ) (k : ℕ)
    (hx : x ∉ Ico a b) : step a b h k x = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  exact indicator_of_notMem (fun h => hx (mem_whole hab hi h)) _

private theorem step_integrand (a b : ℝ) (v : ℝ) (k i : ℕ) :
    Integrable ((cell a b k i).indicator (fun _ => v)) volume := by
  apply (integrable_indicator_iff (show MeasurableSet (cell a b k i) from measurableSet_Ico)).mpr
  exact integrableOn_const (by simp [cell, Real.volume_Ico])

private theorem step_integrable (a b : ℝ) (h : ℕ → ℕ → ℝ) (k : ℕ) :
    Integrable (step a b h k) volume :=
  integrable_finsetSum _ (fun i _ => step_integrand a b (h k i) k i)

private theorem step_integral (hab : a ≤ b) (h : ℕ → ℕ → ℝ) (k : ℕ) :
    (∫ x, step a b h k x) = width a b k * ∑ i ∈ Finset.range (k+1), h k i := by
  unfold step
  rw [integral_finsetSum _ (fun i _ => step_integrand a b (h k i) k i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell, integral_indicator measurableSet_Ico, setIntegral_const,
    Real.volume_real_Ico_of_le (edge_mono hab k (Nat.le_succ i)), smul_eq_mul, edge_succ,
    add_sub_cancel_left]

/-- Integration of the step bounds, with no modulus of continuity assumption. -/
theorem sum_bounds (hab : a ≤ b) (h : ℕ → ℕ → ℝ)
    (hbound : ∀ k i x, x ∈ cell a b k i → 0 ≤ h k i ∧ h k i ≤ gaussianPDFReal 0 1 x)
    (hlim : ∀ (x : ℝ) (j : ℕ → ℕ), (∀ k, x ∈ cell a b k (j k)) →
      Tendsto (fun k => h k (j k)) atTop (𝓝 (gaussianPDFReal 0 1 x))) :
    (∀ k, 0 ≤ width a b k * ∑ i ∈ Finset.range (k+1), h k i ∧
      width a b k * ∑ i ∈ Finset.range (k+1), h k i ≤ (gaussianReal 0 1).real (Ico a b)) ∧
      Tendsto (fun k => width a b k * ∑ i ∈ Finset.range (k+1), h k i) atTop
        (𝓝 ((gaussianReal 0 1).real (Ico a b))) := by
  let f := (Ico a b).indicator (gaussianPDFReal 0 1)
  have hf : Integrable f volume := (integrable_gaussianPDFReal _ _).indicator measurableSet_Ico
  have he : (gaussianReal 0 1).real (Ico a b) = ∫ x, f x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0),
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      ← integral_indicator measurableSet_Ico]
  have hs (k : ℕ) (x : ℝ) : 0 ≤ step a b h k x ∧ step a b h k x ≤ f x := by
    by_cases hx : x ∈ Ico a b
    · obtain ⟨i, hi, hmem⟩ := find_cell k hx
      rw [step_at hab h hi hmem, show f x = _ from indicator_of_mem hx _]
      exact hbound k i x hmem
    · rw [step_outside hab h k hx, show f x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl, le_rfl⟩
  rw [he]
  simp_rw [← step_integral hab h]
  constructor
  · intro k
    exact ⟨integral_nonneg (fun x => (hs k x).1),
      integral_mono (step_integrable a b h k) hf (fun x => (hs k x).2)⟩
  apply tendsto_integral_of_dominated_convergence f
    (fun k => (step_integrable a b h k).aestronglyMeasurable) hf
  · intro k
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hs k x).1]
      exact (hs k x).2
  · refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Ico a b
    · choose j hj hmem using fun k => find_cell k hx
      rw [show f x = _ from indicator_of_mem hx _]
      exact (hlim x j hmem).congr' (Eventually.of_forall fun k => (step_at hab h (hj k) (hmem k)).symm)
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (step_outside hab h k hx).symm)

end Networks.Enum.GaussGrid
