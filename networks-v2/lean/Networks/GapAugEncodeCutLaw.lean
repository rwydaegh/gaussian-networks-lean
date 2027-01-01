import Networks.GapAugEncodeCut
import Networks.CutCovarianceNetwork
import Networks.CutSourceGaussian
import Networks.AccountingCut

/-! Relabeling arbitrary joint input laws and the resulting cut-set value. -/

noncomputable section

namespace Networks.FullRelayChannel

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory Matrix
  CutIndex
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (e : ι ≃ κ) (H : FullRelayChannel κ) (S : Finset ι)

private def inFin : Fin (cutInDim S) ≃ Fin (cutInDim (cutMap e S)) :=
  (Fintype.equivFin (Input S)).symm.trans
    ((inputEquiv e S).trans (Fintype.equivFin (Input (cutMap e S))))

private def outFin : Fin (cutOutDim S) ≃ Fin (cutOutDim (cutMap e S)) :=
  (Fintype.equivFin (Output S)).symm.trans
    ((outputEquiv e S).trans (Fintype.equivFin (Output (cutMap e S))))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] private theorem inFin_label (i : Fin (cutInDim S)) :
    (Fintype.equivFin (Input (cutMap e S))).symm (inFin e S i) =
      inputEquiv e S ((Fintype.equivFin (Input S)).symm i) := by
  simp [inFin]

@[simp] private theorem outFin_label (i : Fin (cutOutDim S)) :
    (Fintype.equivFin (Output (cutMap e S))).symm (outFin e S i) =
      outputEquiv e S ((Fintype.equivFin (Output S)).symm i) := by
  simp [outFin]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private def words : (Option ι → ℝ) ≃ᵐ (Option κ → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.optionCongr e)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] private theorem words_apply (x : Option ι → ℝ) (i : Option ι) :
    words e x (Equiv.optionCongr e i) = x i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (Equiv.optionCongr e) x i

private def outsideWords : ({j // j ∉ S} → ℝ) ≃ᵐ ({j // j ∉ cutMap e S} → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (outsideEquiv e S)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] private theorem outsideWords_apply (x : {j // j ∉ S} → ℝ) (i : {j // j ∉ S}) :
    outsideWords e S x (outsideEquiv e S i) = x i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (outsideEquiv e S) x i

private def spaceEquiv {a b : ℕ} (f : Fin a ≃ Fin b) : Space a ≃ᵐ Space b :=
  (MeasurableEquiv.toLp 2 (Fin a → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) f).trans (MeasurableEquiv.toLp 2 (Fin b → ℝ)))

@[simp] private theorem spaceEquiv_apply {a b : ℕ} (f : Fin a ≃ Fin b)
    (x : Space a) (i : Fin a) :
    (spaceEquiv f x).ofLp (f i) = x.ofLp i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) f x.ofLp i

private theorem spaceEquiv_gaussian {a b : ℕ} (f : Fin a ≃ Fin b) :
    MeasurePreserving (spaceEquiv f) (stdGaussian (Space a)) (stdGaussian (Space b)) := by
  have ht (n : ℕ) :
      MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
        (Measure.pi fun _ : Fin n => gaussianReal 0 1) (stdGaussian (Space n)) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  exact ((ht b).comp (measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) f)).comp
    ((ht a).symm (MeasurableEquiv.toLp 2 _))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] private theorem cutInput_move (x : Option ι → ℝ) (i : Fin (cutInDim S)) :
    (cutInput (cutMap e S) (words e x)).ofLp (inFin e S i) = (cutInput S x).ofLp i := by
  let j := (Fintype.equivFin (Input S)).symm i
  change words e x (((Fintype.equivFin (Input (cutMap e S))).symm (inFin e S i)).map Subtype.val) =
    x (j.map Subtype.val)
  rw [inFin_label]
  have h : (inputEquiv e S j).map Subtype.val = Equiv.optionCongr e (j.map Subtype.val) := by
    cases j <;> rfl
  change words e x ((inputEquiv e S j).map Subtype.val) = _
  rw [h, words_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] private theorem cutOther_move (x : Option ι → ℝ) (i : {j // j ∉ S}) :
    cutOther (cutMap e S) (words e x) (outsideEquiv e S i) = cutOther S x i :=
  words_apply e x (some i.val)

private theorem cutMatrix_move (i : Fin (cutOutDim S)) (j : Fin (cutInDim S)) :
    (pullback e H).cutMatrix S i j =
      H.cutMatrix (cutMap e S) (outFin e S i) (inFin e S j) := by
  change (pullback e H).realCrossing S ((Fintype.equivFin (Output S)).symm i)
      ((Fintype.equivFin (Input S)).symm j) =
    H.realCrossing (cutMap e S) ((Fintype.equivFin (Output (cutMap e S))).symm (outFin e S i))
      ((Fintype.equivFin (Input (cutMap e S))).symm (inFin e S j))
  rw [realCrossing_pullback]
  simp only [submatrix_apply, outFin_label, inFin_label]

private theorem cutOtherGain_move (i : Fin (cutOutDim S)) (j : {j // j ∉ S}) :
    (pullback e H).cutOtherGain S i j =
      H.cutOtherGain (cutMap e S) (outFin e S i) (outsideEquiv e S j) := by
  unfold cutOtherGain
  rw [outFin_label]
  cases (Fintype.equivFin (Output S)).symm i <;> rfl

private theorem cutSignal_move (x : Option ι → ℝ) (i : Fin (cutOutDim S)) :
    (H.cutSignal (cutMap e S) (words e x)).ofLp (outFin e S i) =
      ((pullback e H).cutSignal S x).ofLp i := by
  simp only [cutSignal, PiLp.add_apply, toEuclideanLin, toLpLin_apply,
    mulVec, dotProduct, cutShift]
  rw [← (inFin e S).sum_comp (fun j => H.cutMatrix (cutMap e S) (outFin e S i) j *
    (cutInput (cutMap e S) (words e x)).ofLp j)]
  rw [← (outsideEquiv e S).sum_comp (fun j => H.cutOtherGain (cutMap e S) (outFin e S i) j *
    cutOther (cutMap e S) (words e x) j)]
  simp only [cutInput_move, cutOther_move, cutMatrix_move, cutOtherGain_move]

private def cutSamples :
    ((Option ι → ℝ) × Space (cutOutDim S)) ≃ᵐ
      ((Option κ → ℝ) × Space (cutOutDim (cutMap e S))) :=
  (words e).prodCongr (spaceEquiv (outFin e S))

private theorem cutSamples_preserving (μ : Measure (Option ι → ℝ)) [IsProbabilityMeasure μ] :
    MeasurePreserving (cutSamples e S) (cutLaw μ S)
      (cutLaw (μ.map (words e)) (cutMap e S)) :=
  (show MeasurePreserving (words e) μ (μ.map (words e)) from ⟨(words e).measurable, rfl⟩).prod
    (spaceEquiv_gaussian (outFin e S))

private theorem cutInput_stat :
    (cutInput (cutMap e S) ∘ Prod.fst) ∘ cutSamples e S =
      spaceEquiv (inFin e S) ∘ (cutInput S ∘ Prod.fst) := by
  funext w
  apply (MeasurableEquiv.toLp 2 _).symm.injective
  funext j
  obtain ⟨i,rfl⟩ := (inFin e S).surjective j
  change (cutInput (cutMap e S) (words e w.1)).ofLp (inFin e S i) =
    (spaceEquiv (inFin e S) (cutInput S w.1)).ofLp (inFin e S i)
  rw [cutInput_move, spaceEquiv_apply]

private theorem cutOther_stat :
    (cutOther (cutMap e S) ∘ Prod.fst) ∘ cutSamples e S =
      outsideWords e S ∘ (cutOther S ∘ Prod.fst) := by
  funext w j
  obtain ⟨i,rfl⟩ := (outsideEquiv e S).surjective j
  change cutOther (cutMap e S) (words e w.1) (outsideEquiv e S i) =
    outsideWords e S (cutOther S w.1) (outsideEquiv e S i)
  rw [cutOther_move, outsideWords_apply]

private theorem cutObservation_stat :
    H.cutObservation (cutMap e S) ∘ cutSamples e S =
      spaceEquiv (outFin e S) ∘ (pullback e H).cutObservation S := by
  funext w
  apply (MeasurableEquiv.toLp 2 _).symm.injective
  funext j
  obtain ⟨i,rfl⟩ := (outFin e S).surjective j
  change (H.cutSignal (cutMap e S) (words e w.1) + spaceEquiv (outFin e S) w.2).ofLp
      (outFin e S i) =
    (spaceEquiv (outFin e S) (((pullback e H).cutSignal S w.1) + w.2)).ofLp (outFin e S i)
  rw [spaceEquiv_apply]
  simp only [PiLp.add_apply, cutSignal_move, spaceEquiv_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem admissible_move {μ : Measure (Option ι → ℝ)} (hμ : cutAdmissible μ) :
    cutAdmissible (μ.map (words e)) := by
  let : IsProbabilityMeasure μ := hμ.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (words e).measurable.aemeasurable).mpr inferInstance,
    fun j => ?_⟩
  obtain ⟨i,rfl⟩ := (Equiv.optionCongr e).surjective j
  refine ⟨?_, ?_⟩
  · rw [memLp_map_measure_iff (measurable_pi_apply _).aestronglyMeasurable
      (words e).measurable.aemeasurable]
    change MemLp (fun x => words e x (Equiv.optionCongr e i)) 2 μ
    simpa only [words_apply] using (hμ.2 i).1
  · rw [integral_map (words e).measurable.aemeasurable ((measurable_pi_apply _).pow_const _).aestronglyMeasurable]
    simpa only [words_apply] using (hμ.2 i).2

section Info

open Accounting.KL (info_map_le)

variable {Ω A B A' B' : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace A'] [MeasurableSpace B'] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem info_equiv_right {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) (f : B ≃ᵐ B') : info μ X (f ∘ Y) = info μ X Y := by
  apply le_antisymm (info_map_le μ hX hY f.measurable)
  have he := info_map_le μ hX (f.measurable.comp hY) f.symm.measurable
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using he

private theorem info_equiv {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) (f : A ≃ᵐ A') (g : B ≃ᵐ B') :
    info μ (f ∘ X) (g ∘ Y) = info μ X Y := by
  rw [info_equiv_right (f.measurable.comp hX) hY g, info_comm (f.measurable.comp hX) hY,
    info_equiv_right hY hX f, info_comm hY hX]

end Info

set_option maxHeartbeats 1500000 in
private theorem cutInformation_move {μ : Measure (Option ι → ℝ)} (hμ : cutAdmissible μ) :
    (pullback e H).cutInformation μ S = H.cutInformation (μ.map (words e)) (cutMap e S) := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure (μ.map (words e)) := (admissible_move e hμ).1
  let X : ((Option ι → ℝ) × Space (cutOutDim S)) → Space (cutInDim S) :=
    FullRelayChannel.cutInput S ∘ Prod.fst
  let Y := (pullback e H).cutObservation S
  let Z : ((Option ι → ℝ) × Space (cutOutDim S)) → _ :=
    FullRelayChannel.cutOther S ∘ Prod.fst
  let X' : ((Option κ → ℝ) × Space (cutOutDim (cutMap e S))) → Space (cutInDim (cutMap e S)) :=
    FullRelayChannel.cutInput (cutMap e S) ∘ Prod.fst
  let Y' := H.cutObservation (cutMap e S)
  let Z' : ((Option κ → ℝ) × Space (cutOutDim (cutMap e S))) → _ :=
    FullRelayChannel.cutOther (cutMap e S) ∘ Prod.fst
  let ν := cutLaw μ S
  let ν' := cutLaw (μ.map (words e)) (cutMap e S)
  have hX : Measurable X := (measurable_cutInput S).comp measurable_fst
  have hY : Measurable Y := (pullback e H).measurable_cutObservation S
  have hZ : Measurable Z := (measurable_cutOther S).comp measurable_fst
  have hX' : Measurable X' := (measurable_cutInput _).comp measurable_fst
  have hY' : Measurable Y' := H.measurable_cutObservation _
  have hZ' : Measurable Z' := (measurable_cutOther _).comp measurable_fst
  have hZEq : info ν' Y' Z' = info ν Y Z := by
    rw [← SourceCut.info_pullback (cutSamples_preserving e S μ) hY' hZ']
    change info ν (Y' ∘ cutSamples e S) (Z' ∘ cutSamples e S) = _
    dsimp only [Z']
    rw [cutObservation_stat, cutOther_stat]
    exact info_equiv hY hZ (spaceEquiv (outFin e S)) (outsideWords e S)
  have hPairEq : info ν' Y' (fun w => (Z' w, X' w)) = info ν Y (fun w => (Z w, X w)) := by
    rw [← SourceCut.info_pullback (cutSamples_preserving e S μ) hY' (hZ'.prodMk hX')]
    change info ν (Y' ∘ cutSamples e S) (fun w => ((Z' ∘ cutSamples e S) w,
      (X' ∘ cutSamples e S) w)) = _
    dsimp only [Z', X']
    rw [cutObservation_stat, cutOther_stat, cutInput_stat]
    exact info_equiv hY (hZ.prodMk hX) (spaceEquiv (outFin e S))
      ((outsideWords e S).prodCongr (spaceEquiv (inFin e S)))
  have hFinite : info ν Y Z ≠ ∞ := by
    rw [info_comm hY hZ]
    exact (pullback e H).cutOther_info_finite hμ S
  have hLeft := info_chain (μ := ν) hY hX hZ
  have hRight := info_chain (μ := ν') hY' hX' hZ'
  rw [hRight, hLeft, hZEq] at hPairEq
  have hEq := (ENNReal.add_right_inj hFinite).mp hPairEq
  rw [cutInformation_eq, cutInformation_eq]
  exact ((conditionalInfo_comm hY hX hZ).symm.trans hEq.symm).trans
    (conditionalInfo_comm hY' hX' hZ')

theorem cutSet_pullback_le : (pullback e H).cutSet ≤ H.cutSet := by
  unfold cutSet
  apply iSup_le
  intro μ
  have h' := admissible_move e μ.property
  refine le_iSup_of_le ⟨μ.val.map (words e), h'⟩ ?_
  apply le_iInf
  intro T
  have h := iInf_le (fun S : Finset ι => (pullback e H).cutInformation μ.val S)
    (cutMap e.symm T)
  rw [cutInformation_move e H (cutMap e.symm T) μ.property] at h
  have hm : cutMap e (cutMap e.symm T) = T := by
    simpa only [Equiv.symm_symm] using cutMap_symm e.symm T
  rwa [hm] at h

theorem cutSet_pullback : (pullback e H).cutSet = H.cutSet := by
  apply le_antisymm (cutSet_pullback_le e H)
  simpa only [pullback_symm_pullback] using cutSet_pullback_le e.symm (pullback e H)

theorem cutSetBits_pullback : (pullback e H).cutSetBits = H.cutSetBits := by
  simp only [cutSetBits, cutSet_pullback]

end Networks.FullRelayChannel
