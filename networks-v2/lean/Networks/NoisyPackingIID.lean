import Networks.NoisyPackingLetters
import Networks.NoisyPackingDecoder
import Networks.NoisyCoverSpace

/-! Lift the single-use exponential test to Gaussian blocks. Proposal
variances can be different at every relay. -/

noncomputable section

namespace Networks.NoisyPacking

open MeasureTheory ProbabilityTheory NoisyCode NoisyTrajectory Letters.Channel NoisyCover
open scoped ENNReal NNReal Classical

variable {ι : Type} {n : ℕ}

abbrev FreshLetter (ι : Type) := (ℝ × (ι → ℝ)) × (ι → ℝ)

def spliceLetter (S : Finset ι) (x : ScalarInput ι) (v : FreshLetter ι) : ScalarInput ι :=
  (v.1.1, refresh (↑S) x.2.1 v.1.2, refresh (↑S) x.2.2.1 v.2, x.2.2.2)

theorem measurable_spliceLetter (S : Finset ι) (x : ScalarInput ι) :
    Measurable (spliceLetter S x) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk ?_
    (Measurable.prodMk ?_ measurable_const))
  · refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ (↑S : Set ι)
    · simp only [refresh_of_mem _ _ h]
      fun_prop
    · simp only [refresh_of_notMem _ _ h]
      exact measurable_const
  · refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ (↑S : Set ι)
    · simp only [refresh_of_mem _ _ h]
      fun_prop
    · simp only [refresh_of_notMem _ _ h]
      exact measurable_const

def assemble (w : Fin n → FreshLetter ι) : Fresh ι n :=
  ((WithLp.toLp 2 fun j => (w j).1.1, fun i => WithLp.toLp 2 fun j => (w j).1.2 i),
    fun i => WithLp.toLp 2 fun j => (w j).2 i)

theorem coord_splice (S : Finset ι) (x : ScoreInput ι n)
    (w : Fin n → FreshLetter ι) (j : Fin n) :
    coord (splice S x (assemble w)) j = spliceLetter S (coord x j) (w j) := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext i
    by_cases hi : i ∈ S <;> simp [coord, splice, spliceLetter, assemble, refresh, hi]
  · funext i
    by_cases hi : i ∈ S <;> simp [coord, splice, spliceLetter, assemble, refresh, hi]

variable [Fintype ι]

abbrev freshLetterLaw (v : ι → ℝ≥0) : Measure (FreshLetter ι) :=
  ((gaussianReal 0 1).prod (relayLaw ι)).prod (Measure.pi fun i => gaussianReal 0 (v i))

private theorem transpose (I : Type) [Fintype I] (p : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (p i)] :
    MeasurePreserving (fun (w : I → ι → ℝ) i j => w j i)
      (Measure.pi fun _ : I => Measure.pi p)
      (Measure.pi fun i => Measure.pi fun _ : I => p i) := by
  let e := (MeasurableEquiv.curry ι I ℝ).symm
  have he : MeasurePreserving e (Measure.pi fun i => Measure.pi fun _ : I => p i)
      (Measure.pi fun u : ι × I => p u.1) := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hu : e ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext x
      simp [e, Set.mem_pi, Prod.forall, MeasurableEquiv.coe_curry_symm]
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), hu, Measure.pi_pi,
      Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
  have h : MeasurePreserving (fun (w : I → ι → ℝ) (u : ι × I) => w u.2 u.1)
      (Measure.pi fun _ : I => Measure.pi p) (Measure.pi fun u : ι × I => p u.1) := by
    have hm : Measurable (fun (w : I → ι → ℝ) (u : ι × I) => w u.2 u.1) := by fun_prop
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hu : (fun (w : I → ι → ℝ) (u : ι × I) => w u.2 u.1) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j => Set.univ.pi fun i => s (i, j) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Prod.forall]
      exact forall_comm
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hu, Measure.pi_pi,
      Fintype.prod_prod_type]
    simp only [Measure.pi_pi]
    exact Finset.prod_comm
  exact he.symm.comp h

private theorem assemble_vectors (v : ι → ℝ≥0) :
    MeasurePreserving (fun (w : Fin n → ι → ℝ) i => WithLp.toLp 2 (fun j => w j i))
      (Measure.pi fun _ : Fin n => Measure.pi fun i => gaussianReal 0 (v i))
      (Measure.pi fun i => gaussianCompressionLaw (0 : Space n) (v i)) :=
  (measurePreserving_pi _ _ (f := fun _ => @WithLp.toLp 2 (Fin n → ℝ))
    fun _ => ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, rfl⟩).comp
      (transpose (Fin n) (fun i => gaussianReal 0 (v i)))

theorem measurePreserving_assemble (v : ι → ℝ≥0) :
    MeasurePreserving (assemble (n := n) (ι := ι))
      (Measure.pi fun _ : Fin n => freshLetterLaw v)
      (freshLaw (stdGaussian (Space n)) (fun i => gaussianCompressionLaw 0 (v i))) := by
  have hs : MeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) (stdGaussian (Space n)) :=
    ⟨(MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable, map_pi_eq_stdGaussian⟩
  have hr := assemble_vectors (n := n) (fun _ : ι => 1)
  simp_rw [gaussianCompressionLaw_zero_one] at hr
  have hx := (hs.prod hr).comp (measurePreserving_arrowProdEquivProdArrow ℝ (ι → ℝ) (Fin n)
    (fun _ => gaussianReal 0 1) (fun _ => relayLaw ι))
  exact (hx.prod (assemble_vectors v)).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _)

theorem normalized_blockScore {f : Finset ι → ScalarInput ι → ℝ}
    (hf : ∀ S, Measurable (f S)) (v : ι → ℝ≥0)
    (hn : ∀ S x, (∫⁻ w, ENNReal.ofReal (Real.exp (f S (spliceLetter S x w)))
      ∂freshLetterLaw v) ≤ 1) :
    Normalized (stdGaussian (Space n)) (fun i => gaussianCompressionLaw 0 (v i))
      (blockScore f) := by
  intro S x
  refine le_trans ((measurePreserving_assemble v).lintegral_comp
    (((measurable_blockScore hf S).comp (measurable_splice S x)).exp.ennreal_ofReal)).ge ?_
  simp only [Function.comp_apply, blockScore, coord_splice]
  exact sum_score_normalized (fun _ : Fin n => freshLetterLaw v)
    (fun j w => f S (spliceLetter S (coord x j) w))
    (fun j => (hf S).comp (measurable_spliceLetter S _)) (fun j => hn S (coord x j))

end Networks.NoisyPacking
