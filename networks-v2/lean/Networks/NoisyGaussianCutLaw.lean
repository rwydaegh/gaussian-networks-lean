import Networks.NoisyGaussianCoordinates

/-! Read the cut variables from one common independent scalar Gaussian law. -/

noncomputable section

namespace Networks.FullRelayChannel

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)
open NoisyGaussian NoisyTrajectory

set_option maxHeartbeats 850000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev Inside := GaussianInside (ι := ι)
private abbrev Outside := GaussianOutside (ι := ι)
private abbrev card (α : Type) [Fintype α] := Fintype.card α

private theorem gather_law {α : Type} [Fintype α] :
    MeasurePreserving (gaussianGather : (α → ℝ) → _) (relayLaw α) (gaussianUnit (card α)) := by
  have h : MeasurePreserving (fun v : α → ℝ => v ∘ gaussianIndices α) (relayLaw α)
      (relayLaw (Fin (card α))) := by
    let e := Fintype.equivFin α
    have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin (card α) => ℝ) e :
        (α → ℝ) → Fin (card α) → ℝ) = fun v => v ∘ gaussianIndices α := by
      funext v i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      simp only [Function.comp_apply, gaussianIndices, show Fintype.equivFin α = e by rfl,
        Equiv.symm_apply_apply]
    rw [← he]
    exact measurePreserving_piCongrLeft (fun _ : Fin (card α) => gaussianReal 0 1) e
  have h₂ : MeasurePreserving (@WithLp.toLp 2 (Fin (card α) → ℝ))
      (relayLaw (Fin (card α))) (gaussianUnit (card α)) := by
    refine ⟨WithLp.measurable_toLp 2 _, ?_⟩
    change _ = multivariateGaussian (0 : Space (card α)) 1
    rw [multivariateGaussian_zero_one]
    exact map_pi_eq_stdGaussian
  exact h₂.comp h

private theorem scalar_coordinates_indep :
    iIndepFun (fun (i : ι) (x : ι → ℝ) => x i) (relayLaw ι) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)

private theorem subfamily_law {α : Type} [Fintype α] (e : α → ι) (he : e.Injective) :
    (relayLaw ι).map (fun v j => v (e j)) = relayLaw α := by
  have hi := (scalar_coordinates_indep (ι := ι)).precomp he
  have hm (j : α) : AEMeasurable (fun x : ι → ℝ => x (e j)) (relayLaw ι) :=
    (measurable_pi_apply (e j)).aemeasurable
  rw [hi.map_fun_eq_pi_map hm]
  congr 1
  funext j
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) (e j)).map_eq

private theorem split_law (S : Finset ι) :
    MeasurePreserving (fun v : ι → ℝ => ((fun i : Inside S => v i.val), (fun i : Outside S => v i.val)))
      (relayLaw ι) ((relayLaw (Inside S)).prod (relayLaw (Outside S))) := by
  let r : (ι → ℝ) → (Inside S → ℝ) := fun v i => v i.val
  let t : (ι → ℝ) → (Outside S → ℝ) := fun v i => v i.val
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
  have ht : Measurable t := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hd : Disjoint (S : Set ι) (S : Set ι)ᶜ := disjoint_compl_right
  have hi : IndepFun r t (relayLaw ι) :=
    (scalar_coordinates_indep (ι := ι)).indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  refine ⟨hr.prodMk ht, ?_⟩
  have he := hi.map_prod_eq_prod_map_map hr.aemeasurable ht.aemeasurable
  change (relayLaw ι).map (fun v => (r v, t v)) = _
  rw [he, subfamily_law (fun i : Inside S => i.val) Subtype.val_injective,
    subfamily_law (fun i : Outside S => i.val) Subtype.val_injective]

private theorem gather_option_law {α : Type} [Fintype α] :
    MeasurePreserving (fun v : (α → ℝ) × ℝ => gaussianGather (fun i => i.elim v.2 v.1))
      ((relayLaw α).prod (gaussianReal 0 1)) (gaussianUnit (card (Option α))) := by
  have h : MeasurePreserving (fun v : (α → ℝ) × ℝ => fun i : Option α => i.elim v.2 v.1)
      ((relayLaw α).prod (gaussianReal 0 1)) (relayLaw (Option α)) := by
    refine ⟨?_, ?_⟩
    · apply Measurable.of_eval
      intro i
      cases i with
      | none => exact measurable_snd
      | some i => exact (measurable_pi_apply i).comp measurable_fst
    · let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℝ)).symm
      have he : (fun (v : (α → ℝ) × ℝ) (i : Option α) => i.elim v.2 v.1) = e := by
        funext v i
        cases i <;> rfl
      rw [he]
      exact Measure.pi_map_piOptionEquivProd (fun _ : Option α => gaussianReal 0 1)
  exact gather_law.comp h

/-- The input blocks made from the source and an independent vector of
    relay inputs are independent standard Gaussian vectors. -/
theorem gaussianInput_partition_law (S : Finset ι) :
    MeasurePreserving (fun p : ℝ × (ι → ℝ) => (gaussianInputCut S p.1 p.2, gaussianInputOther S p.2))
      ((gaussianReal 0 1).prod (relayLaw ι))
      ((gaussianUnit (card (CutIndex.Input S))).prod (gaussianUnit (card (Outside S)))) := by
  have h := (MeasurePreserving.id (gaussianReal 0 1)).prod (split_law S)
  have h' := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (gaussianReal 0 1) (relayLaw (Inside S)) (relayLaw (Outside S)))
  have hs : MeasurePreserving (Prod.swap : ℝ × (Inside S → ℝ) → _)
      ((gaussianReal 0 1).prod (relayLaw (Inside S))) ((relayLaw (Inside S)).prod (gaussianReal 0 1)) :=
    Measure.measurePreserving_swap
  exact (((gather_option_law.comp hs).prod gather_law).comp h').comp h

private theorem observation_partition_law (S : Finset ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => (gaussianOutsideObs S p.2 p.1, gaussianInsideObs S p.1))
      ((relayLaw ι).prod (gaussianReal 0 1))
      ((gaussianUnit (card (CutIndex.Output S))).prod (gaussianUnit (card (Inside S)))) := by
  have h := (split_law S).prod (MeasurePreserving.id (gaussianReal 0 1))
  have h' := measurePreserving_prodAssoc (relayLaw (Inside S)) (relayLaw (Outside S)) (gaussianReal 0 1)
  exact ((gather_option_law.prod gather_law).comp Measure.measurePreserving_swap).comp (h'.comp h)

private theorem quantization_partition_law (S : Finset ι) :
    MeasurePreserving (fun p : ι → ℝ => (gaussianInputOther S p, gaussianInsideObs S p))
      (relayLaw ι) ((gaussianUnit (card (Outside S))).prod (gaussianUnit (card (Inside S)))) :=
  ((gather_law.prod gather_law).comp Measure.measurePreserving_swap).comp (split_law S)

/-- Injection of complementary relay quantizers into the outside receiver
    vector. Its destination row is zero. -/
def gaussianQuantizerInjection (S : Finset ι) :
    Matrix (Fin (card (CutIndex.Output S))) (Fin (card (Outside S))) ℝ :=
  fun i j => if gaussianIndices (CutIndex.Output S) i = some (gaussianIndices (Outside S) j) then 1 else 0

private theorem gram_injection (S : Finset ι) :
    gaussianQuantizerInjection S * (gaussianQuantizerInjection S)ᵀ =
      quantizationMask (fun i => (gaussianIndices (CutIndex.Output S) i).isSome) := by
  classical
  ext i j
  change (∑ k, gaussianQuantizerInjection S i k * gaussianQuantizerInjection S j k) = _
  cases h : gaussianIndices (CutIndex.Output S) i with
  | none =>
    by_cases hij : i = j
    · subst j
      simp [gaussianQuantizerInjection, h, quantizationMask, diagonal]
    · simp [gaussianQuantizerInjection, h, quantizationMask, diagonal, hij]
  | some u =>
    let t := (gaussianIndices (Outside S)).symm u
    have ht : gaussianIndices (Outside S) t = u := (gaussianIndices (Outside S)).apply_symm_apply u
    have he (k : Fin (card (Outside S))) : u = gaussianIndices (Outside S) k ↔ t = k :=
      (Equiv.symm_apply_eq _).symm
    have hj : gaussianIndices (CutIndex.Output S) j = some u ↔ i = j := by
      rw [← h, (gaussianIndices (CutIndex.Output S)).injective.eq_iff, eq_comm]
    simp only [gaussianQuantizerInjection, h, Option.some.injEq, he, ite_mul, one_mul, zero_mul,
      Fintype.sum_ite_eq, ht, hj, quantizationMask, diagonal, Matrix.of_apply, h,
      Option.isSome_some, ite_true]

private theorem add_quantizer_law (S : Finset ι) :
    MeasurePreserving (fun p : Space (card (Outside S)) × Space (card (CutIndex.Output S)) =>
      (gaussianQuantizerInjection S).toEuclideanLin p.1 + p.2)
      ((gaussianUnit (card (Outside S))).prod (gaussianUnit (card (CutIndex.Output S))))
      (multivariateGaussian 0 (noiseCov (fun i => (gaussianIndices (CutIndex.Output S) i).isSome))) := by
  refine ⟨((gaussianQuantizerInjection S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    measurable_fst).add measurable_snd, ?_⟩
  rw [gaussian_add _ PosSemidef.one PosSemidef.one, Matrix.mul_one, gram_injection]
  congr 1
  unfold quantizationMask noiseCov
  rw [← diagonal_one, diagonal_add]
  congr 1
  funext i
  cases h : (gaussianIndices (CutIndex.Output S) i).isSome <;> norm_num [h]

section Products

variable {A B C D E F : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
  (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) (e : Measure E) (f : Measure F)
  [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
  [IsProbabilityMeasure d] [IsProbabilityMeasure e] [IsProbabilityMeasure f]

private theorem swap_law : MeasurePreserving Prod.swap (a.prod b) (b.prod a) :=
  Measure.measurePreserving_swap

omit [IsProbabilityMeasure a] in
private theorem assoc_law : MeasurePreserving MeasurableEquiv.prodAssoc
    ((a.prod b).prod c) (a.prod (b.prod c)) := measurePreserving_prodAssoc a b c

omit [IsProbabilityMeasure a] in
private theorem unassoc_law : MeasurePreserving MeasurableEquiv.prodAssoc.symm
    (a.prod (b.prod c)) ((a.prod b).prod c) :=
  MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc a b c)

private theorem swap_middle_law :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h := assoc_law a b (c.prod d)
  have h' := (assoc_law c b d).comp (((swap_law b c).prod (MeasurePreserving.id d)).comp
    (unassoc_law b c d))
  exact (unassoc_law a c (b.prod d)).comp (((MeasurePreserving.id a).prod h').comp h)

/-- Rearrange independent product factors to group the outer and inner noises. -/
private theorem rearrange_law :
    MeasurePreserving (fun p : ((A × B) × (C × D)) × (E × F) =>
      (((p.1.2.1, (p.2.1, p.1.1.1)), p.1.2.2), (p.1.1.2, p.2.2)))
      (((a.prod b).prod (c.prod d)).prod (e.prod f))
      (((c.prod (e.prod a)).prod d).prod (b.prod f)) := by
  have h₁ := ((swap_law a c).prod (swap_law b d)).comp (swap_middle_law a b c d)
  have h₂ := (assoc_law (c.prod a) (d.prod b) (e.prod f)).comp
    (h₁.prod (MeasurePreserving.id (e.prod f)))
  have h₃ := (unassoc_law (c.prod a) (d.prod e) (b.prod f)).comp
    (((MeasurePreserving.id (c.prod a)).prod (swap_middle_law d b e f)).comp h₂)
  have h₄ := (((swap_law a e).prod (MeasurePreserving.id d)).comp
    (unassoc_law a e d)).comp ((MeasurePreserving.id a).prod (swap_law d e))
  have h₅ := (unassoc_law c (e.prod a) d).comp
    (((MeasurePreserving.id c).prod h₄).comp (assoc_law c a (d.prod e)))
  exact (h₅.prod (MeasurePreserving.id (b.prod f))).comp h₃

end Products

/-- Change from the shared scalar experiment to a cut's vector experiment. -/
def toGaussianCutSample (_ : FullRelayChannel ι) (S : Finset ι) (w : Letter ι) :
    CutExperiment.Sample (card (CutIndex.Input S)) (card (CutIndex.Output S))
      (card (Inside S)) (card (Outside S)) :=
  (((gaussianInputCut S w.1.2.1 w.1.2.2,
    (gaussianQuantizerInjection S).toEuclideanLin (gaussianInputOther S w.2) +
      gaussianOutsideObs S w.1.1.2 w.1.1.1), gaussianInputOther S w.1.2.2),
      (gaussianInsideObs S w.1.1.1, gaussianInsideObs S w.2))

/-- Under the common scalar law each cut has exactly its specified joint law. -/
theorem toGaussianCutSample_measurePreserving (H : FullRelayChannel ι) (S : Finset ι) :
    MeasurePreserving (H.toGaussianCutSample S) (letterLaw ι) (H.gaussianCutExperiment S).law := by
  let X := gaussianUnit (card (CutIndex.Input S))
  let W := gaussianUnit (card (Outside S))
  let Y := gaussianUnit (card (CutIndex.Output S))
  let Z := gaussianUnit (card (Inside S))
  have h := ((observation_partition_law S).prod (gaussianInput_partition_law S)).prod
    (quantization_partition_law S)
  have hr := rearrange_law Y Z X W W Z
  have hc := (((MeasurePreserving.id X).prod (add_quantizer_law S)).prod
    (MeasurePreserving.id W)).prod (MeasurePreserving.id (Z.prod Z))
  exact hc.comp (hr.comp h)

end Networks.FullRelayChannel
