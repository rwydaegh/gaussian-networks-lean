import Networks.NoisyGaussianCutLaw

/-! The coordinates in the scalar and vector cut observations agree. -/

noncomputable section

namespace Networks.FullRelayChannel

open MeasureTheory ProbabilityTheory Matrix
open Letters.Channel (Space)
open NoisyGaussian NoisyTrajectory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem mat_gather_apply {a b : Type} [Fintype a] [Fintype b]
    (A : Matrix b a ℝ) (x : a → ℝ) (i : Fin (Fintype.card b)) :
    ((A.submatrix (gaussianIndices b) (gaussianIndices a)).toEuclideanLin (gaussianGather x)) i =
      ∑ j : a, A (gaussianIndices b i) j * x j := by
  change (∑ j : Fin (Fintype.card a), A (gaussianIndices b i) (gaussianIndices a j) *
    x (gaussianIndices a j)) = _
  exact Equiv.sum_comp (gaussianIndices a) (fun j => A (gaussianIndices b i) j * x j)

private theorem quantizer_apply (S : Finset ι) (q : ι → ℝ)
    (i : Fin (Fintype.card (CutIndex.Output S))) :
    ((gaussianQuantizerInjection S).toEuclideanLin (gaussianInputOther S q)) i =
      (gaussianIndices (CutIndex.Output S) i).elim 0 (fun j => q j.val) := by
  classical
  change (∑ j : Fin (Fintype.card (GaussianOutside S)), gaussianQuantizerInjection S i j *
    q (gaussianIndices (GaussianOutside S) j).val) = _
  cases h : gaussianIndices (CutIndex.Output S) i with
  | none => simp [gaussianQuantizerInjection, h]
  | some u =>
    have he (k : Fin (Fintype.card (GaussianOutside S))) :
        u = gaussianIndices (GaussianOutside S) k ↔ (gaussianIndices (GaussianOutside S)).symm u = k :=
      (Equiv.symm_apply_eq _).symm
    simp [gaussianQuantizerInjection, h, he, ite_mul]

omit [DecidableEq ι] in
private theorem gain_diag_zero (H : FullRelayChannel ι) (i : ι) : H.gain i i = 0 := by
  by_contra hn
  exact Nat.lt_irrefl _ (H.acyclic i i hn)

private theorem sum_fintype_instance {α : Type} (F G : Fintype α) (f : α → ℝ) :
    (@Finset.univ α F).sum f = (@Finset.univ α G).sum f := by
  cases Subsingleton.elim F G
  rfl

/-- The shared scalar samples give exactly the outside observations in
    the Gaussian vector cut model, with the destination kept raw. -/
theorem gaussianOutsideObs_scalarInput (H : FullRelayChannel ι) (S : Finset ι) (w : Letter ι) :
    gaussianOutsideObs S (scalarInput H w).2.2.2 (scalarInput H w).2.2.1 =
      (H.gaussianCutExperiment S).outsideObs (H.toGaussianCutSample S w) := by
  let x := w.1.2.2
  let xs := w.1.2.1
  let z := w.1.1.1
  let zd := w.1.1.2
  let q := w.2
  ext i
  have hB := mat_gather_apply (H.realCrossing S)
    (fun j : CutIndex.Input S => j.elim xs (fun j => x j.val)) i
  have hK := mat_gather_apply (outsideGains H S) (fun j : GaussianOutside S => x j.val) i
  change (gaussianIndices (CutIndex.Output S) i).elim (scalarInput H w).2.2.2
      (fun j => (scalarInput H w).2.2.1 j.val) =
    (((H.gaussianCutExperiment S).crossing.toEuclideanLin (gaussianInputCut S xs x)) i +
      (((gaussianQuantizerInjection S).toEuclideanLin (gaussianInputOther S q)) i +
        (gaussianOutsideObs S zd z) i)) +
      ((H.gaussianCutExperiment S).outsideKnown.toEuclideanLin (gaussianInputOther S x)) i
  have he : (gaussianOutsideObs S zd z) i =
      (gaussianIndices (CutIndex.Output S) i).elim zd (fun j => z j.val) := rfl
  rw [quantizer_apply, he]
  dsimp only [gaussianCutExperiment, gaussianInputCut, gaussianInputOther]
  rw [hB, hK, Fintype.sum_option]
  cases h : gaussianIndices (CutIndex.Output S) i with
  | none =>
    let f : ι → ℝ := fun j => (H.sink j : ℝ) * x j
    let si := ∑ j : GaussianInside S, f j.val
    let so := ∑ j : GaussianOutside S, f j.val
    have hs : si + so = ∑ j, f j := by
      dsimp only [si, so]
      convert Fintype.sum_subtype_add_sum_subtype (fun j : ι => j ∈ S) f using 1
      exact congrArg₂ (· + ·) (sum_fintype_instance _ _ _) (sum_fintype_instance _ _ _)
    simp only [scalarInput, CutIndex.realCrossing, CutIndex.crossing, Matrix.map_apply,
      outsideGains, Option.elim, zero_add]
    change (H.direct : ℝ) * xs + (∑ j, f j) + zd = (H.direct : ℝ) * xs + si + zd + so
    rw [← hs]
    abel
  | some u =>
    let f : ι → ℝ := fun j => (H.gain u.val j : ℝ) * x j
    let si := ∑ j : GaussianInside S, f j.val
    let so := ∑ j : GaussianOutside S, f j.val
    have hs : si + so = ∑ j, f j := by
      dsimp only [si, so]
      convert Fintype.sum_subtype_add_sum_subtype (fun j : ι => j ∈ S) f using 1
      exact congrArg₂ (· + ·) (sum_fintype_instance _ _ _) (sum_fintype_instance _ _ _)
    simp only [scalarInput, scalarResidual, gain_diag_zero, Rat.cast_zero, zero_mul, sub_zero,
      CutIndex.realCrossing, CutIndex.crossing, Matrix.map_apply, outsideGains, Option.elim]
    change (H.source u.val : ℝ) * xs + (∑ j, f j) + z u.val + q u.val =
      (H.source u.val : ℝ) * xs + si + (q u.val + z u.val) + so
    rw [← hs]
    abel

end Networks.FullRelayChannel
