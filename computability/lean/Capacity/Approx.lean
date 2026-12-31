import Letters.Channel
import Letters.ShiftLaw
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Strictly power-admissible independent inputs can be approximated by
independent finite laws. The same quantizer is used at both receivers. -/

noncomputable section

namespace Capacity.Channel

open MeasureTheory ProbabilityTheory Filter Letters.Channel
open scoped Topology

variable {n : ℕ}

local notation "γ" => stdGaussian (Space n)

/-- Information at one receiver under independent draws from the two
sample laws, with the second input treated as noise. -/
def smoothedInfoOf {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → Space n) (Y : Γ → Space n) : ℝ :=
  Letters.Smoothed.entropy (μ.prod ν)
    (fun p => A.toEuclideanLin (X p.1) + B.toEuclideanLin (Y p.2)) -
  Letters.Smoothed.entropy ν (fun y => B.toEuclideanLin (Y y))

/-- The same information for inputs parametrized by independent standard
Gaussian draws. -/
def smoothedInfo (A B : Matrix (Fin n) (Fin n) ℝ) (X Y : Space n → Space n) : ℝ :=
  Letters.Smoothed.entropy (Measure.prod γ γ)
    (fun p => A.toEuclideanLin (X p.1) + B.toEuclideanLin (Y p.2)) -
  Letters.Smoothed.entropy γ (fun y => B.toEuclideanLin (Y y))

/-- The same information for finite independent input laws. -/
def finiteInfo {I J : Type} [Fintype I] [Fintype J] (A B : Matrix (Fin n) (Fin n) ℝ)
    (p : Letters.Entropy.Law I) (q : Letters.Entropy.Law J) (U : I → Space n)
    (V : J → Space n) : ℝ :=
  Letters.Entropy.entropy (Letters.ShiftLaw.mix p q)
    (fun ij => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2)) -
  Letters.Entropy.entropy q (fun j => B.toEuclideanLin (V j))

open Letters.Smoothed Letters.Quantize

private theorem lin_quantize_bound (L : Space n →L[ℝ] Space n) (x : Space n) (m : ℕ) :
    ‖L (quantizer m x)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le m x) (norm_nonneg _))) 2

section InputLaws

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Gaussian-smoothed information converges under pointwise quantization,
with no moment assumption beyond integrability of the squared norms. -/
theorem tendsto_smoothedInfoOf (A B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Space n}
    {Y : Γ → Space n} (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) μ)
    (eY : Integrable (fun y => ‖Y y‖ ^ 2) ν) :
    Tendsto (fun m => smoothedInfoOf μ ν A B (quantizer m ∘ X) (quantizer m ∘ Y)) atTop
      (𝓝 (smoothedInfoOf μ ν A B X Y)) := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  let M := B.toEuclideanLin.toContinuousLinearMap
  have hx (m : ℕ) := (quantizer m).measurable.comp hX
  have hy (m : ℕ) := (quantizer m).measurable.comp hY
  unfold smoothedInfoOf
  refine Tendsto.sub ?_ ?_
  · refine tendsto_entropy
      ((L.continuous.measurable.comp (hX.comp measurable_fst)).add
        (M.continuous.measurable.comp (hY.comp measurable_snd)))
      (fun m => (L.continuous.measurable.comp ((hx m).comp measurable_fst)).add
        (M.continuous.measurable.comp ((hy m).comp measurable_snd)))
      ((((eX.comp_fst ν).const_mul (‖L‖ ^ 2)).add
        ((eY.comp_snd μ).const_mul (‖M‖ ^ 2))).const_mul 2) ?_ ?_
    · intro m p
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (add_sq_le.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (lin_quantize_bound L (X p.1) m) (lin_quantize_bound M (Y p.2) m))
        (by norm_num)
    · intro p
      exact ((L.continuous.continuousAt.tendsto.comp (tendsto_quantizer (X p.1))).add
        (M.continuous.continuousAt.tendsto.comp (tendsto_quantizer (Y p.2))))
  · exact tendsto_entropy (M.continuous.measurable.comp hY)
      (fun m => M.continuous.measurable.comp (hy m)) (eY.const_mul (‖M‖ ^ 2))
      (fun m y => lin_quantize_bound M (Y y) m)
      (fun y => M.continuous.continuousAt.tendsto.comp (tendsto_quantizer (Y y)))

section Finite

variable {I J : Type} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    {F : Ω → I} {G : Γ → J}

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem law_ext {p q : Letters.Entropy.Law I}
    (h : ∀ i, p.prob i = q.prob i) : p = q := by
  cases p
  cases q
  simp only [Letters.Entropy.Law.mk.injEq]
  exact funext h

private theorem mix_law (hF : Measurable F) (hG : Measurable G) :
    law (μ.prod ν) (Prod.map F G) = Letters.ShiftLaw.mix (law μ F) (law ν G) := by
  have h (i : I × J) :
      (law (μ.prod ν) (Prod.map F G)).prob i =
        (Letters.ShiftLaw.mix (law μ F) (law ν G)).prob i := by
    change (Measure.map (Prod.map F G) (μ.prod ν)).real {i} =
      (μ.map F).real {i.1} * (ν.map G).real {i.2}
    rw [← Measure.map_prod_map μ ν hF hG, ← Set.singleton_prod_singleton,
      measureReal_prod_prod]
  exact law_ext h

private theorem finiteInfo_eq (A B : Matrix (Fin n) (Fin n) ℝ)
    (hF : Measurable F) (hG : Measurable G) (U : I → Space n) (V : J → Space n) :
    smoothedInfoOf μ ν A B (U ∘ F) (V ∘ G) = finiteInfo A B (law μ F) (law ν G) U V := by
  unfold smoothedInfoOf finiteInfo
  change entropy (μ.prod ν)
    ((fun ij : I × J => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2)) ∘ Prod.map F G) -
    entropy ν ((fun j => B.toEuclideanLin (V j)) ∘ G) = _
  rw [finite_entropy (hF.prodMap hG), mix_law hF hG, finite_entropy hG]

private theorem energy_eq (hF : Measurable F) (U : I → Space n) :
    (∑ i, (law μ F).prob i * ‖U i‖ ^ 2) = ∫ x, ‖U (F x)‖ ^ 2 ∂μ := by
  have hi : Integrable (fun i => ‖U i‖ ^ 2) (μ.map F) := Integrable.of_finite
  rw [← integral_map hF.aemeasurable hi.aestronglyMeasurable, integral_fintype hi]
  rfl

end Finite

/-- At every positive tolerance, both finite laws retain strict energy
slack and their sum information is within that tolerance from below. -/
theorem finite_approximation_of_measures (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → Space n) (Y : Γ → Space n)
    (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) μ) (eY : Integrable (fun y => ‖Y y‖ ^ 2) ν)
    (pX : (∫ x, ‖X x‖ ^ 2 ∂μ) < (n : ℝ) * (1 / 2))
    (pY : (∫ y, ‖Y y‖ ^ 2 ∂ν) < (n : ℝ) * (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (p : Letters.Entropy.Law I) (q : Letters.Entropy.Law J)
      (U : I → Space n) (V : J → Space n),
      (∑ i, p.prob i * ‖U i‖ ^ 2) < (n : ℝ) * (1 / 2) ∧
      (∑ j, q.prob j * ‖V j‖ ^ 2) < (n : ℝ) * (1 / 2) ∧
      (smoothedInfoOf μ ν A B X Y + smoothedInfoOf ν μ D C Y X) - ε ≤
        finiteInfo A B p q U V + finiteInfo D C q p V U := by
  have ht := (tendsto_smoothedInfoOf A B hX hY eX eY).add
    (tendsto_smoothedInfoOf D C hY hX eY eX)
  have he := ht.eventually (lt_mem_nhds (sub_lt_self _ hε))
  obtain ⟨m, hm⟩ := he.exists
  let Xq : Ω → Space n := quantizer m ∘ X
  let Yq : Γ → Space n := quantizer m ∘ Y
  let I := Set.range Xq
  let J := Set.range Yq
  let _ : Fintype I := (finite_range m X).fintype
  let _ : Fintype J := (finite_range m Y).fintype
  have hx : Measurable (Set.rangeFactorization Xq) :=
    ((quantizer m).measurable.comp hX).rangeFactorization
  have hy : Measurable (Set.rangeFactorization Yq) :=
    ((quantizer m).measurable.comp hY).rangeFactorization
  refine ⟨I, J, inferInstance, inferInstance,
    law μ (Set.rangeFactorization Xq), law ν (Set.rangeFactorization Yq),
    Subtype.val, Subtype.val, ?_, ?_, ?_⟩
  · rw [energy_eq hx]
    exact (power_le hX.aemeasurable eX m).trans_lt pX
  · rw [energy_eq hy]
    exact (power_le hY.aemeasurable eY m).trans_lt pY
  · rw [← finiteInfo_eq A B hx hy, ← finiteInfo_eq D C hy hx]
    exact hm.le

end InputLaws

theorem tendsto_smoothedInfo (A B : Matrix (Fin n) (Fin n) ℝ) {X Y : Space n → Space n}
    (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) γ)
    (eY : Integrable (fun y => ‖Y y‖ ^ 2) γ) :
    Tendsto (fun m => smoothedInfo A B (quantizer m ∘ X) (quantizer m ∘ Y)) atTop
      (𝓝 (smoothedInfo A B X Y)) :=
  tendsto_smoothedInfoOf A B hX hY eX eY

/-- Finite approximation for independent standard Gaussian draws passed
through measurable input maps. -/
theorem finite_approximation (A B C D : Matrix (Fin n) (Fin n) ℝ) (X Y : Space n → Space n)
    (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) γ) (eY : Integrable (fun y => ‖Y y‖ ^ 2) γ)
    (pX : (∫ x, ‖X x‖ ^ 2 ∂γ) < (n : ℝ) * (1 / 2))
    (pY : (∫ y, ‖Y y‖ ^ 2 ∂γ) < (n : ℝ) * (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (p : Letters.Entropy.Law I) (q : Letters.Entropy.Law J)
      (U : I → Space n) (V : J → Space n),
      (∑ i, p.prob i * ‖U i‖ ^ 2) < (n : ℝ) * (1 / 2) ∧
      (∑ j, q.prob j * ‖V j‖ ^ 2) < (n : ℝ) * (1 / 2) ∧
      (smoothedInfo A B X Y + smoothedInfo D C Y X) - ε ≤
        finiteInfo A B p q U V + finiteInfo D C q p V U :=
  finite_approximation_of_measures A B C D X Y hX hY eX eY pX pY hε

end Capacity.Channel
