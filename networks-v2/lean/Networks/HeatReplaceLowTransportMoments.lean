import Networks.HeatReplaceLowTransportKernel
import Networks.CutCovarianceMoments

/-! Marginal moment and bilinear identities for the actual copy experiment. -/

noncomputable section

namespace Networks.Heat.Resample

open MeasureTheory Letters.Channel Matrix
open scoped ENNReal InnerProductSpace

variable {Ω J U : Type*} {A : Type} [Fintype Ω] [Fintype A] [Fintype J]
  [MeasurableSpace J] [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace U]
variable {rest : Ω → J} {n : ℕ}

theorem memLp_copyNoiseLaw_ambient (m : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) (hr : Measurable rest) (ν : J → Measure U)
    {f : U → Space n} {s : ℝ≥0∞} (hf : Measurable f)
    (hL : MemLp (fun y : Ω × U => f y.2) s (wordNoiseLaw p rest ν)) :
    MemLp (fun y => f y.2) s (copyNoiseLaw m p observe rest ν) := by
  apply (memLp_map_measure_iff hf.aestronglyMeasurable measurable_snd.aemeasurable).mp
  rw [copyNoiseLaw_map_ambient m p hp observe hr ν]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable measurable_snd.aemeasurable).mpr hL

theorem integral_copyNoiseLaw_ambient (m : ℕ) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (observe : Ω → A) (hr : Measurable rest) (ν : J → Measure U)
    {f : U → ℝ} (hf : Measurable f) :
    (∫ y, f y.2 ∂copyNoiseLaw m p observe rest ν) =
      ∫ y, f y.2 ∂wordNoiseLaw p rest ν := by
  calc
    _ = ∫ y, f y ∂(copyNoiseLaw m p observe rest ν).map Prod.snd :=
      (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ y, f y ∂(wordNoiseLaw p rest ν).map Prod.snd := by
      rw [copyNoiseLaw_map_ambient m p hp observe hr ν]
    _ = _ := integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable

private theorem inner_eq_sum (M : Matrix (Fin n) (Fin n) ℝ) (x y : Space n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ∑ i, ∑ j, (x i * y j) * M i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change dotProduct (fun i => x i) (M.mulVec (fun i => y i)) = _
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem measurable_coord (i : Fin n) : Measurable (fun x : Space n => x i) :=
  (PiLp.proj (𝕜 := ℝ) (p := 2) (fun _ : Fin n => ℝ) i).continuous.measurable

private theorem measurable_matrix_inner {Z : Type*} [MeasurableSpace Z]
    {δ G : Z → Space n} (hδ : Measurable δ) (hG : Measurable G)
    {M : Z → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Measurable (fun z => M z i j)) :
    Measurable (fun z => ⟪δ z, (M z).toEuclideanLin (G z)⟫_ℝ) := by
  simp_rw [inner_eq_sum]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (((measurable_coord i).comp hδ).mul ((measurable_coord j).comp hG)).mul (hM i j)

private theorem inner_integrable {μ : Measure U} {δ G : U → Space n}
    (hδ : MemLp δ 2 μ) (hG : MemLp G 2 μ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun y => ⟪δ y, M.toEuclideanLin (G y)⟫_ℝ) μ := by
  simp_rw [inner_eq_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((Capacity.Channel.memLp_coordinate hδ i).integrable_mul
      (Capacity.Channel.memLp_coordinate hG j)).mul_const (M i j)

private theorem integral_inner_eq_sum {μ : Measure U} {δ G : U → Space n}
    (hδ : MemLp δ 2 μ) (hG : MemLp G 2 μ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (∫ y, ⟪δ y, M.toEuclideanLin (G y)⟫_ℝ ∂μ) =
      ∑ i, ∑ j, (∫ y, δ y i * G y j ∂μ) * M i j := by
  simp_rw [inner_eq_sum]
  have hi (i j : Fin n) : Integrable (fun y => (δ y i * G y j) * M i j) μ :=
    ((Capacity.Channel.memLp_coordinate hδ i).integrable_mul
      (Capacity.Channel.memLp_coordinate hG j)).mul_const (M i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun _ _ => integral_mul_const _ _

variable [MeasurableSingletonClass Ω] [MeasurableSingletonClass A]

set_option maxHeartbeats 1000000 in
/-- Passing to the sample-average coefficient preserves the actual scalar pairing.
The original displacement may depend on the conditioning words and the ambient noise. -/
theorem integral_copyNoiseLaw_inner_rest {m : ℕ} (hm : 0 < m) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (observe : Ω → A) (rest : Ω → J) (ν : J → Measure U)
    (M : A → Matrix (Fin n) (Fin n) ℝ) {δ : J → U → Space n} {G : U → Space n}
    (hδ : Measurable (fun z : J × U => δ z.1 z.2)) (hG : Measurable G)
    (hδ₂ : ∀ z, MemLp (δ z) 2 (ν z)) (hG₂ : ∀ z, MemLp G 2 (ν z)) :
    (∫ y, ⟪δ y.1.1 y.2, (averageMatrix M y.1.2).toEuclideanLin (G y.2)⟫_ℝ
      ∂copyNoiseLaw m p observe rest ν) =
      ∫ y, ⟪δ (rest y.1) y.2, (M (observe y.1)).toEuclideanLin (G y.2)⟫_ℝ
        ∂wordNoiseLaw p rest ν := by
  let f (z : (J × (Fin m → A)) × U) :=
    ⟪δ z.1.1 z.2, (averageMatrix M z.1.2).toEuclideanLin (G z.2)⟫_ℝ
  let g (z : Ω × U) := ⟪δ (rest z.1) z.2, (M (observe z.1)).toEuclideanLin (G z.2)⟫_ℝ
  have hfδ : Measurable (fun z : (J × (Fin m → A)) × U => δ z.1.1 z.2) :=
    hδ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hgδ : Measurable (fun z : Ω × U => δ (rest z.1) z.2) :=
    hδ.comp (((measurable_of_finite rest).comp measurable_fst).prodMk measurable_snd)
  have hf : Measurable f := measurable_matrix_inner hfδ (hG.comp measurable_snd)
    (fun i j => (measurable_of_finite (fun x : Fin m → A => averageMatrix M x i j)).comp
      (measurable_snd.comp measurable_fst))
  have hg : Measurable g := measurable_matrix_inner hgδ (hG.comp measurable_snd)
    (fun i j => (measurable_of_finite (fun ω : Ω => M (observe ω) i j)).comp measurable_fst)
  change (∫ y, f y ∂copyNoiseLaw m p observe rest ν) = ∫ y, g y ∂wordNoiseLaw p rest ν
  rw [integral_copyNoiseLaw p hp observe rest ν f hf
    (fun z x => inner_integrable (hδ₂ z) (hG₂ z) (averageMatrix M x)), wordNoiseLaw,
    integral_finiteKernelLaw p (ν ∘ rest) hp g hg
      (fun ω => inner_integrable (hδ₂ (rest ω)) (hG₂ (rest ω)) (M (observe ω)))]
  simp only [f, g, Function.comp_apply, integral_inner_eq_sum (hδ₂ _) (hG₂ _)]
  exact conditional_iidAverage_matrix_pair hm p hp observe rest M
    (fun z i j => ∫ y, δ z y i * G y j ∂ν z)

end Networks.Heat.Resample
