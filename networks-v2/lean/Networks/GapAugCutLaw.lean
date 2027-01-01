import Networks.GapAugCutGaussian
import Networks.GapAugCutShape
import Networks.CutCovarianceNetwork

/-! The shared Gaussian input law and its conditional cut covariance. -/

noncomputable section

namespace Networks.GapAugCut

open Gap Matrix MeasureTheory ProbabilityTheory Letters.Channel Letters.Smoothed FullRelayChannel
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

/-- The transmitter at a node sends the normal variable with its assigned label. -/
def witnessInput (z : Physical m p ι → ℝ) : Physical m p ι → ℝ :=
  fun a => z (share a)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_witnessInput : Measurable (witnessInput : (Physical m p ι → ℝ) → _) :=
  Measurable.of_eval fun a => measurable_pi_apply (share a)

/-- The same joint Gaussian law is used for every cut. -/
def witnessLaw : Measure (Physical m p ι → ℝ) :=
  (latentLaw (Physical m p ι)).map witnessInput

instance witnessLaw_probability : IsProbabilityMeasure (witnessLaw : Measure (Physical m p ι → ℝ)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_witnessInput.aemeasurable).mpr inferInstance

theorem witness_admissible : cutAdmissible (witnessLaw : Measure (Physical m p ι → ℝ)) := by
  refine ⟨inferInstance, fun a => ⟨?_, ?_⟩⟩
  · apply (memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable
      measurable_witnessInput.aemeasurable).mpr
    exact latent_moment (share a)
  · rw [witnessLaw, integral_map measurable_witnessInput.aemeasurable
      ((measurable_pi_apply a).pow_const 2).aestronglyMeasurable]
    change (∫ z, (z (share a)) ^ 2 ∂latentLaw (Physical m p ι)) ≤ 1
    have he : (latentLaw (Physical m p ι)).map (fun z => z (share a)) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Physical m p ι => gaussianReal 0 1) (share a)).map_eq
    calc
      _ = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
        rw [← he]
        have hsq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
        exact (integral_map (μ := latentLaw (Physical m p ι))
          (φ := fun z : Physical m p ι → ℝ => z (share a))
          (measurable_pi_apply (share a)).aemeasurable hsq.aestronglyMeasurable).symm
      _ ≤ 1 := by
        have hv := variance_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        simpa [integral_id_gaussianReal] using hv.le

private def preimages : Physical m p ι → Finset (Physical m p ι)
  | some (.main (.H _)) => ∅
  | some (.main (.U i)) => {some (.main (.U i)), some (.main (.H i))}
  | a => {a}

omit [Fintype ι] in
private theorem mem_preimages (a b : Physical m p ι) :
    b ∈ preimages a ↔ share b = a := by
  cases a with
  | none =>
    cases b with
    | none => simp [preimages, share]
    | some b =>
      cases b with
      | main b => cases b <;> simp [preimages, share]
      | _ => simp [preimages, share]
  | some a =>
    cases b with
    | none =>
      cases a with
      | main a => cases a <;> simp [preimages, share]
      | _ => simp [preimages, share]
    | some b =>
      cases a <;> cases b
      all_goals
        try cases ‹Node ι›
        all_goals
          try cases ‹Node ι›
          all_goals simp [preimages, share]

private theorem sum_preimages (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (r a : Physical m p ι) :
    ∑ b ∈ preimages a, physicalGain C h focus r b = labelGain C h focus r a := by
  cases a with
  | none => simp [preimages, labelGain]
  | some a =>
    cases a with
    | main a => cases a <;> simp [preimages, labelGain]
    | _ => simp [preimages, labelGain]

private theorem sum_labels (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (r : Physical m p ι) (z : Physical m p ι → ℝ) :
    ∑ a, labelGain C h focus r a * z a = ∑ b, physicalGain C h focus r b * z (share b) := by
  rw [← Finset.sum_fiberwise Finset.univ share (fun b => physicalGain C h focus r b * z (share b))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← sum_preimages, Finset.sum_mul]
  have he : preimages a = Finset.univ.filter (fun b => share b = a) := by
    ext b
    simp [mem_preimages]
  rw [← he]
  apply Finset.sum_congr rfl
  intro b hb
  rw [(mem_preimages a b).mp hb]

private def inputEmbedding (S : Finset (AugNode m p ι)) : CutIndex.Input S ↪ Physical m p ι :=
  ⟨inputNode, by
    intro a b hab
    cases a <;> cases b <;> simp_all⟩

private theorem sum_available (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) (r : CutIndex.Output S) (z : Physical m p ι → ℝ) :
    ∑ a, residual C h focus S a r * z a =
      ∑ b : CutIndex.Input S, physicalGain C h focus (outputNode r) (inputNode b) *
        (if available S (share (inputNode b)) then z (share (inputNode b)) else 0) := by
  have he (a : Physical m p ι) : residual C h focus S a r * z a =
      labelGain C h focus (outputNode r) a * (if available S a then z a else 0) := by
    by_cases ha : available S a <;> simp [residual, ha]
  simp_rw [he]
  rw [sum_labels]
  let e := inputEmbedding S
  let f (b : Physical m p ι) := physicalGain C h focus (outputNode r) b *
    (if available S (share b) then z (share b) else 0)
  change ∑ b, f b = ∑ b : CutIndex.Input S, f (e b)
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b hb hnot
  have hd : ¬ available S (share b) := by
    cases b with
    | none => exact (hnot (Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩)).elim
    | some b =>
      have hn : b ∉ S := fun hi => hnot (Finset.mem_map.mpr ⟨some ⟨b, hi⟩, Finset.mem_univ _, rfl⟩)
      exact not_available_right S b hn
  simp [f, hd]


private theorem cutMatrix_eq (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) (i : Fin (cutOutDim S)) (j : Fin (cutInDim S)) :
    (full C h focus m p).cutMatrix S i j = physicalGain C h focus
      (outputNode ((Fintype.equivFin (CutIndex.Output S)).symm i))
      (inputNode ((Fintype.equivFin (CutIndex.Input S)).symm j)) := by
  unfold cutMatrix
  simp only [Matrix.submatrix_apply]
  generalize (Fintype.equivFin (CutIndex.Output S)).symm i = a
  generalize (Fintype.equivFin (CutIndex.Input S)).symm j = b
  cases a <;> cases b <;>
    simp [CutIndex.realCrossing, CutIndex.crossing, physicalGain, full, augChannel]

private def residualMatrix (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) : Matrix (Fin (cutOutDim S)) (Physical m p ι) ℝ :=
  of (fun i a => residual C h focus S a ((Fintype.equivFin (CutIndex.Output S)).symm i))

private theorem residual_indep (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) :
    IndepFun (fun z => (residualMatrix C h focus S).toEuclideanLin (WithLp.toLp 2 z))
      (cutOther S ∘ witnessInput) (latentLaw (Physical m p ι)) := by
  let live : Set (Physical m p ι) := {a | available S a}
  let M := residualMatrix C h focus S
  let W : (live → ℝ) → Space (cutOutDim S) := fun z =>
    M.toEuclideanLin (WithLp.toLp 2 (fun a => if ha : a ∈ live then z ⟨a, ha⟩ else 0))
  let V : ({a // a ∉ live} → ℝ) → ({a // a ∉ S} → ℝ) := fun z a =>
    z ⟨share (some a.val), not_available_right S a a.property⟩
  have hW : Measurable W := by
    apply M.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro a
    by_cases ha : a ∈ live <;> simp only [ha, dite_true, dite_false]
    · exact measurable_pi_apply _
    · exact measurable_const
  have hV : Measurable V := Measurable.of_eval fun a => measurable_pi_apply _
  have he : iIndepFun (fun a => (Function.eval a : (Physical m p ι → ℝ) → ℝ))
      (latentLaw (Physical m p ι)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsplit := he.indepFun_set live liveᶜ
    (Set.disjoint_left.mpr fun _ h h' => h' h) (fun a => measurable_pi_apply a)
  have hW' : (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) =
      W ∘ (fun z (a : live) => z a.val) := by
    funext z
    apply WithLp.ofLp_injective
    funext i
    change (∑ a, M i a * z a) = ∑ a, M i a * (if ha : a ∈ live then z a else 0)
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : a ∈ live
    · simp [h]
    · have hnot : ¬ available S a := h
      simp [M, residualMatrix, residual, h, hnot]
  rw [hW']
  exact hsplit.comp hW hV

set_option maxHeartbeats 1400000 in
/-- The cut information of the shared Gaussian law is the Gram determinant of
the coefficients of exactly the labels that remain hidden. -/
theorem witness_information (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) :
    ((full C h focus m p).cutInformation witnessLaw S).toReal =
      columnRate (residual C h focus S) Finset.univ := by
  let B := (full C h focus m p).cutMatrix S
  let M := residualMatrix C h focus S
  let L : (Physical m p ι → ℝ) → {a // a ∉ S} → ℝ := cutOther S ∘ witnessInput
  let W : (Physical m p ι → ℝ) → Space (cutOutDim S) :=
    fun z => M.toEuclideanLin (WithLp.toLp 2 z)
  let e := (Fintype.equivFin (CutIndex.Input S)).symm
  let c (j : Fin (cutInDim S)) := share (inputNode (e j))
  let g (u : {a // a ∉ S} → ℝ) := B.toEuclideanLin (WithLp.toLp 2 (fun j =>
    if ha : available S (c j) then 0 else u (known_of_not_available ha).choose))
  have hL : Measurable L := (measurable_cutOther S).comp measurable_witnessInput
  have hW : Measurable W := M.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    (MeasurableEquiv.toLp 2 _).measurable
  have hg : Measurable g := by
    apply B.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    apply (MeasurableEquiv.toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro j
    by_cases ha : available S (c j) <;> simp only [ha, dite_true, dite_false]
    · exact measurable_const
    · exact measurable_pi_apply _
  have hsplit : ((B.toEuclideanLin ∘ cutInput S) ∘ witnessInput) = fun z => W z + g (L z) := by
    funext z
    apply WithLp.ofLp_injective
    funext i
    let r := (Fintype.equivFin (CutIndex.Output S)).symm i
    change ∑ j, B i j * z (c j) = (∑ a, residual C h focus S a r * z a) +
      ∑ j, B i j * (if ha : available S (c j) then 0 else L z (known_of_not_available ha).choose)
    rw [sum_available C h focus S r z, ← e.sum_comp]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hb : B i j = physicalGain C h focus (outputNode r) (inputNode (e j)) :=
      cutMatrix_eq C h focus S i j
    change B i j * z (c j) = physicalGain C h focus (outputNode r) (inputNode (e j)) *
      (if available S (c j) then z (c j) else 0) +
      B i j * (if ha : available S (c j) then 0 else L z (known_of_not_available ha).choose)
    by_cases ha : available S (c j)
    · rw [ite_eq_left ha, dite_eq_left ha, mul_zero, add_zero, hb]
    · have hx : L z (known_of_not_available ha).choose = z (c j) := by
        change z (share (some (known_of_not_available ha).choose.val)) = z (c j)
        rw [(known_of_not_available ha).choose_spec]
      rw [ite_eq_right ha, dite_eq_right ha, mul_zero, zero_add, hx]
  have hinit := ((full C h focus m p).cutInformation_entropy witness_admissible S).2
  change ((full C h focus m p).cutInformation witnessLaw S).toReal = _
  rw [hinit]
  change entropyGiven witnessLaw (cutOther S) (B.toEuclideanLin ∘ cutInput S) - _ = _
  have hpush : entropyGiven witnessLaw (cutOther S) (B.toEuclideanLin ∘ cutInput S) =
      entropyGiven (latentLaw (Physical m p ι)) L ((B.toEuclideanLin ∘ cutInput S) ∘ witnessInput) :=
    CutCovariance.entropyGiven_of_map_eq (ρ := witnessLaw) measurable_witnessInput (measurable_cutOther S)
      (B.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (measurable_cutInput S)) rfl
  rw [hpush]
  rw [hsplit]
  change entropyGiven (latentLaw (Physical m p ι)) L (fun z => W z + g (L z)) - _ = _
  rw [entropyGiven_translate hL hW hg, Letters.GaussianChannel.entropyGiven_indep hL hW
    (residual_indep C h focus S)]
  change entropy (latentLaw (Physical m p ι)) (fun z => M.toEuclideanLin (WithLp.toLp 2 z)) - _ = _
  calc
    _ = Real.log (1 + M * Mᵀ).det / 2 := entropy_latent M
    _ = _ := by
      rw [columnRate, columnNoise_univ]
      have hdet := CutIndex.det_gram_submatrix (of fun r a => residual C h focus S a r)
        (Equiv.refl _) (Fintype.equivFin (CutIndex.Output S)).symm
      change (1 + M * Mᵀ).det = _ at hdet
      rw [hdet]

end Networks.GapAugCut
