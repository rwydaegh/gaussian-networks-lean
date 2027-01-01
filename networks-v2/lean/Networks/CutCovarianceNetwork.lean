import Networks.CutCovariance
import Networks.CutIndex
import Networks.CutEstimate
import Networks.FullRelayModel
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The cut-set objective over arbitrary joint input laws of the relay network. -/

noncomputable section

namespace Networks.FullRelayChannel

open Letters.Channel Letters.ScoreTest Letters.Smoothed Letters.OutputDivergence
  MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev cutInDim (S : Finset ι) := Fintype.card (CutIndex.Input S)

abbrev cutOutDim (S : Finset ι) := Fintype.card (CutIndex.Output S)

/-- The transmitting side consists of the source and the selected relays. -/
def cutInput (S : Finset ι) (x : Option ι → ℝ) : Space (cutInDim S) :=
  WithLp.toLp 2 fun i =>
    x (((Fintype.equivFin (CutIndex.Input S)).symm i).map Subtype.val)

/-- The conditioning inputs are those sent by relays outside the cut. -/
def cutOther (S : Finset ι) (x : Option ι → ℝ) : {i // i ∉ S} → ℝ :=
  fun i => x (some i.val)

def cutMatrix (H : FullRelayChannel ι) (S : Finset ι) :
    Matrix (Fin (cutOutDim S)) (Fin (cutInDim S)) ℝ :=
  (CutIndex.realCrossing H.toRelayChannel H.direct S).submatrix
    (Fintype.equivFin (CutIndex.Output S)).symm (Fintype.equivFin (CutIndex.Input S)).symm

/-- Gain from a relay outside the cut to a receiving row. -/
def cutOtherGain (H : FullRelayChannel ι) (S : Finset ι)
    (i : Fin (cutOutDim S)) (j : {j // j ∉ S}) : ℝ :=
  match (Fintype.equivFin (CutIndex.Output S)).symm i with
  | none => H.sink j.val
  | some r => H.gain r.val j.val

/-- The receiving contribution that is determined by the conditioning inputs. -/
def cutShift (H : FullRelayChannel ι) (S : Finset ι)
    (u : {i // i ∉ S} → ℝ) : Space (cutOutDim S) :=
  WithLp.toLp 2 fun i => ∑ j, H.cutOtherGain S i j * u j

def cutSignal (H : FullRelayChannel ι) (S : Finset ι) (x : Option ι → ℝ) :
    Space (cutOutDim S) :=
  (H.cutMatrix S).toEuclideanLin (cutInput S x) + H.cutShift S (cutOther S x)

def cutObservation (H : FullRelayChannel ι) (S : Finset ι)
    (p : (Option ι → ℝ) × Space (cutOutDim S)) : Space (cutOutDim S) :=
  H.cutSignal S p.1 + p.2

def cutLaw (μ : Measure (Option ι → ℝ)) (S : Finset ι) :
    Measure ((Option ι → ℝ) × Space (cutOutDim S)) :=
  μ.prod (stdGaussian (Space (cutOutDim S)))

instance (μ : Measure (Option ι → ℝ)) [IsProbabilityMeasure μ] (S : Finset ι) :
    IsProbabilityMeasure (cutLaw μ S) := by
  unfold cutLaw
  infer_instance

/-- The cut information of a probability input law, in nats. -/
def cutInformation (H : FullRelayChannel ι) (μ : Measure (Option ι → ℝ))
    (S : Finset ι) : ℝ≥0∞ := by
  classical
  exact if h : IsProbabilityMeasure μ then
    conditionalInfo (cutLaw μ S) (cutInput S ∘ Prod.fst) (H.cutObservation S)
      (cutOther S ∘ Prod.fst)
    else 0

theorem cutInformation_eq (H : FullRelayChannel ι) (μ : Measure (Option ι → ℝ))
    [IsProbabilityMeasure μ] (S : Finset ι) :
    H.cutInformation μ S =
      conditionalInfo (cutLaw μ S) (cutInput S ∘ Prod.fst) (H.cutObservation S)
        (cutOther S ∘ Prod.fst) := by
  unfold cutInformation
  rw [dite_eq_left (inferInstance : IsProbabilityMeasure μ)]

/-- Per-transmitter power constraints for a single-use probability law. -/
def cutAdmissible (μ : Measure (Option ι → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ i : Option ι, MemLp (fun x => x i) 2 μ ∧
    (∫ x, (x i) ^ 2 ∂μ) ≤ 1

/-- Supremum over joint input laws of the minimum information across all cuts. -/
def cutSet (H : FullRelayChannel ι) : ℝ≥0∞ :=
  ⨆ μ : {μ : Measure (Option ι → ℝ) // cutAdmissible μ},
    ⨅ S : Finset ι, H.cutInformation μ.val S

def cutSetBits (H : FullRelayChannel ι) : ℝ := H.cutSet.toReal / Real.log 2

theorem cutSet_ge (H : FullRelayChannel ι) {μ : Measure (Option ι → ℝ)}
    (hμ : cutAdmissible μ) : (⨅ S, H.cutInformation μ S) ≤ H.cutSet :=
  le_iSup_of_le ⟨μ, hμ⟩ le_rfl

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_cutInput (S : Finset ι) : Measurable (cutInput S) :=
  (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_cutOther (S : Finset ι) : Measurable (cutOther S) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_cutShift (H : FullRelayChannel ι) (S : Finset ι) :
    Measurable (H.cutShift S) := by
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply j)

theorem measurable_cutSignal (H : FullRelayChannel ι) (S : Finset ι) :
    Measurable (H.cutSignal S) :=
  ((H.cutMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    (measurable_cutInput S)).add ((H.measurable_cutShift S).comp (measurable_cutOther S))

theorem measurable_cutObservation (H : FullRelayChannel ι) (S : Finset ι) :
    Measurable (H.cutObservation S) :=
  ((H.measurable_cutSignal S).comp measurable_fst).add measurable_snd

variable {μ : Measure (Option ι → ℝ)}

omit [Fintype ι] [DecidableEq ι] in
theorem memLp_cutInput (hμ : cutAdmissible μ) (S : Finset ι) : MemLp (cutInput S) 2 μ :=
  MemLp.of_eval_piLp fun _ => (hμ.2 _).1

theorem memLp_cutShift (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    MemLp (H.cutShift S ∘ cutOther S) 2 μ := by
  apply MemLp.of_eval_piLp
  intro i
  change MemLp (fun x => ∑ j : {i // i ∉ S},
    H.cutOtherGain S i j * x (some j.val)) 2 μ
  exact memLp_finsetSum Finset.univ fun j _ => (hμ.2 (some j.val)).1.const_mul _

theorem memLp_cutSignal (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    MemLp (H.cutSignal S) 2 μ :=
  ((memLp_cutInput hμ S).continuousLinearMap_comp
    (H.cutMatrix S).toEuclideanLin.toContinuousLinearMap).add (H.memLp_cutShift hμ S)

theorem cutOther_info_finite (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    letI : IsProbabilityMeasure μ := hμ.1
    info (cutLaw μ S) (cutOther S ∘ Prod.fst) (H.cutObservation S) ≠ ∞ := by
  let : IsProbabilityMeasure μ := hμ.1
  have hg : (cutLaw μ S).map Prod.snd = stdGaussian (Space (cutOutDim S)) :=
    measurePreserving_snd.map_eq
  exact (CutCovariance.info_gaussian_entropies
    ((measurable_cutOther S).comp measurable_fst)
    ((H.measurable_cutSignal S).comp measurable_fst) measurable_snd hg
    (indepFun_prod ((measurable_cutOther S).prodMk (H.measurable_cutSignal S)) measurable_id)
    ((H.memLp_cutSignal hμ S).comp_fst _)).1

theorem cutOther_info_residual_finite (H : FullRelayChannel ι)
    (hμ : cutAdmissible μ) (S : Finset ι) :
    letI : IsProbabilityMeasure μ := hμ.1
    info (cutLaw μ S) (cutOther S ∘ Prod.fst)
      (fun p => (H.cutMatrix S).toEuclideanLin (cutInput S p.1) + p.2) ≠ ∞ := by
  let : IsProbabilityMeasure μ := hμ.1
  let X := fun x => (H.cutMatrix S).toEuclideanLin (cutInput S x)
  have hX : Measurable X :=
    (H.cutMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_cutInput S)
  have hX₂ : MemLp X 2 μ := (memLp_cutInput hμ S).continuousLinearMap_comp
    (H.cutMatrix S).toEuclideanLin.toContinuousLinearMap
  have hg : (cutLaw μ S).map Prod.snd = stdGaussian (Space (cutOutDim S)) :=
    measurePreserving_snd.map_eq
  exact (CutCovariance.info_gaussian_entropies
    ((measurable_cutOther S).comp measurable_fst)
    (hX.comp measurable_fst) measurable_snd hg
    (indepFun_prod ((measurable_cutOther S).prodMk hX) measurable_id) (hX₂.comp_fst _)).1

theorem cutInformation_entropy (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    letI : IsProbabilityMeasure μ := hμ.1
    H.cutInformation μ S ≠ ∞ ∧
      (H.cutInformation μ S).toReal =
        entropyGiven μ (cutOther S) ((H.cutMatrix S).toEuclideanLin ∘ cutInput S) -
          noise (cutOutDim S) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hg : (cutLaw μ S).map Prod.snd = stdGaussian (Space (cutOutDim S)) :=
    measurePreserving_snd.map_eq
  have h := CutCovariance.conditionalInfo_gaussian_eq (H.cutMatrix S)
    ((measurable_cutInput S).comp measurable_fst)
    ((measurable_cutOther S).comp measurable_fst) (H.measurable_cutShift S) measurable_snd hg
    (indepFun_prod ((measurable_cutInput S).prodMk (measurable_cutOther S)) measurable_id)
    ((memLp_cutInput hμ S).comp_fst _) ((H.memLp_cutShift hμ S).comp_fst _)
  let Y := (H.cutMatrix S).toEuclideanLin ∘ cutInput S
  have hY : Measurable Y :=
    (H.cutMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_cutInput S)
  have hmap : (cutLaw μ S).map Prod.fst = μ := measurePreserving_fst.map_eq
  have he := CutCovariance.entropyGiven_of_map_eq (μ := cutLaw μ S)
    measurable_fst (measurable_cutOther S) hY hmap
  rw [cutInformation_eq]
  exact ⟨h.1, h.2.trans (congrArg (fun r : ℝ => r - noise (cutOutDim S)) he.symm)⟩

theorem cutInformation_le (H : FullRelayChannel ι) (hμ : cutAdmissible μ) (S : Finset ι) :
    let K := CutCovariance.covariance μ (cutInput S)
    (H.cutInformation μ S).toReal ≤
      Real.log (1 + H.cutMatrix S * K * (H.cutMatrix S)ᵀ).det / 2 := by
  let : IsProbabilityMeasure μ := hμ.1
  have he := (H.cutInformation_entropy hμ S).2
  have hX : Measurable (fun x => (H.cutMatrix S).toEuclideanLin (cutInput S x)) :=
    (H.cutMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_cutInput S)
  have hX₂ : MemLp (fun x => (H.cutMatrix S).toEuclideanLin (cutInput S x)) 2 μ :=
    (memLp_cutInput hμ S).continuousLinearMap_comp (H.cutMatrix S).toEuclideanLin.toContinuousLinearMap
  have hd := entropyGiven_le_entropy (measurable_cutOther S) hX
    ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX₂)
  have hb := CutCovariance.entropy_le_log_det hX hX₂
  rw [CutCovariance.covariance_linear _ (memLp_cutInput hμ S)] at hb
  exact he.le.trans ((sub_le_sub_right hd _).trans hb)

theorem cutBits_eq_gaussianBits (H : FullRelayChannel ι) (S : Finset ι) :
    H.cutBits S = CutUpper.gaussianBits (1 + H.cutMatrix S * (H.cutMatrix S)ᵀ) := by
  unfold cutBits CutUpper.gaussianBits Real.logb cutMatrix
  rw [CutIndex.det_gram_submatrix, H.cast_cutDet]
  ring

theorem cutInformation_le_independent (H : FullRelayChannel ι) (hμ : cutAdmissible μ)
    (S : Finset ι) :
    H.cutInformation μ S ≤ ENNReal.ofReal ((H.cutBits S + (cutInDim S : ℝ) / 2) * Real.log 2) := by
  let : IsProbabilityMeasure μ := hμ.1
  let K := CutCovariance.covariance μ (cutInput S)
  have hK : K.PosSemidef := CutCovariance.covariance_posSemidef
    (measurable_cutInput S) (memLp_cutInput hμ S)
  have htr : K.trace ≤ cutInDim S := CutCovariance.covariance_trace_le_card
    (measurable_cutInput S) (memLp_cutInput hμ S) fun _ => (hμ.2 _).2
  have hb := CutUpper.cut_bits_le_independent_add (H.cutMatrix S) K hK htr
  rw [← H.cutBits_eq_gaussianBits] at hb
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold CutUpper.gaussianBits at hb
  have hg := mul_le_mul_of_nonneg_right hb hlog.le
  have hcancel (x : ℝ) : x / (2 * Real.log 2) * Real.log 2 = x / 2 := by
    field_simp [hlog.ne']
  rw [hcancel] at hg
  rw [← ENNReal.ofReal_toReal (H.cutInformation_entropy hμ S).1]
  exact ENNReal.ofReal_le_ofReal ((H.cutInformation_le hμ S).trans hg)

theorem cutSet_le_cut (H : FullRelayChannel ι) (S : Finset ι) :
    H.cutSet ≤ ENNReal.ofReal ((H.cutBits S + (cutInDim S : ℝ) / 2) * Real.log 2) :=
  iSup_le fun law => (iInf_le _ S).trans (H.cutInformation_le_independent law.property S)

theorem cutSet_finite (H : FullRelayChannel ι) : H.cutSet ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H.cutSet_le_cut ∅)

theorem cutSetBits_le_cut (H : FullRelayChannel ι) (S : Finset ι) :
    H.cutSetBits ≤ H.cutBits S + (cutInDim S : ℝ) / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ H.cutBits S := by
    unfold cutBits Real.logb
    have hd : (1 : ℝ) ≤ H.cutDet S := by exact_mod_cast H.one_le_cutDet S
    exact div_nonneg (div_nonneg (Real.log_nonneg hd) hlog.le) (by norm_num)
  have hnon : 0 ≤ (H.cutBits S + (cutInDim S : ℝ) / 2) * Real.log 2 := by positivity
  exact (div_le_iff₀ hlog).mpr
    ((ENNReal.le_ofReal_iff_toReal_le H.cutSet_finite hnon).mp (H.cutSet_le_cut S))

end Networks.FullRelayChannel
