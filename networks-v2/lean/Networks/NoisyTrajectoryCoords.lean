import Networks.NoisyTrajectoryLaw
import Networks.NoisyTrajectoryLetters
import Networks.EnumNoise

/-! The ideal Gaussian block has independent standard inputs and noises.
Its scalar coordinates are independent copies of the single-use law. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode NoisyPacking NoisyCover
open scoped ENNReal NNReal Classical

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {n b m : ℕ} (H : FullRelayChannel ι)

abbrev standard (n : ℕ) := stdGaussian (Space n)

abbrev blockLetterLaw (ι : Type) [Fintype ι] (n : ℕ) : Measure (Description ι n) :=
  (rawLaw (standard n)).prod (Measure.pi fun _ : ι => standard n)

def test (i : ι) (u : Raw ι n) (q : Space n) := observe H u i + q

theorem measurable_test (i : ι) : Measurable (Function.uncurry (test (n := n) H i)) :=
  ((measurable_observe H i).comp measurable_fst).add measurable_snd

abbrev gaussianTarget (n : ℕ) := target H (standard n) (fun _ => standard n) (test H)

instance (n : ℕ) : IsProbabilityMeasure (gaussianTarget H n) :=
  target_probability H _ _ _ (measurable_test H)

theorem measurePreserving_target :
    MeasurePreserving (input H ∘ ideal (test (n := n) H)) (blockLetterLaw ι n) (gaussianTarget H n) :=
  ⟨(measurable_input H).comp (measurable_ideal _ (measurable_test H)), rfl⟩

theorem source_target (n : ℕ) :
    MeasurePreserving Prod.fst (gaussianTarget H n) (standard n) := by
  refine ⟨measurable_fst, ?_⟩
  rw [← (measurePreserving_target (n := n) H).map_eq,
    Measure.map_map measurable_fst (measurePreserving_target H).measurable]
  have h : MeasurePreserving (fun w : Description ι n => w.1.2.1)
      (blockLetterLaw ι n) (standard n) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_fst)
  exact h.map_eq

theorem relay_target (n : ℕ) (i : ι) :
    MeasurePreserving (fun x => x.2.1 i) (gaussianTarget H n) (standard n) := by
  have hm : Measurable (fun x : ScoreInput ι n => x.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  refine ⟨hm, ?_⟩
  rw [← (measurePreserving_target (n := n) H).map_eq,
    Measure.map_map hm (measurePreserving_target H).measurable]
  have h : MeasurePreserving (fun w : Description ι n => w.1.2.2 i)
      (blockLetterLaw ι n) (standard n) :=
    (measurePreserving_eval _ i).comp (measurePreserving_snd.comp
      (measurePreserving_snd.comp measurePreserving_fst))
  exact h.map_eq

def rawCoord (u : Raw ι n) (j : Fin n) : RawLetter ι :=
  ((fun i => u.1.1 i j, u.1.2 j), u.2.1 j, fun i => u.2.2 i j)

def letter (w : Description ι n) (j : Fin n) : Letter ι :=
  (rawCoord w.1 j, fun i => w.2 i j)

private theorem pairCoords {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure A} {ν : Measure B} {P : Measure C} {Q : Measure D}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : A → Fin n → C} {g : B → Fin n → D}
    (hf : MeasurePreserving f μ (Measure.pi fun _ => P))
    (hg : MeasurePreserving g ν (Measure.pi fun _ => Q)) :
    MeasurePreserving (fun z : A × B => fun j => (f z.1 j, g z.2 j)) (μ.prod ν)
      (Measure.pi fun _ => P.prod Q) :=
  (measurePreserving_arrowProdEquivProdArrow C D (Fin n) (fun _ => P) (fun _ => Q)).symm.comp
    (hf.prod hg)

theorem standardCoords (n : ℕ) :
    MeasurePreserving (fun x : Space n => fun j => x j) (standard n)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) (standard n) :=
    ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  exact h.symm

theorem relayCoords (ι : Type) [Fintype ι] (n : ℕ) :
    MeasurePreserving (fun x : ι → Space n => fun j i => x i j)
      (Measure.pi fun _ : ι => standard n) (Measure.pi fun _ : Fin n => relayLaw ι) :=
  (Enum.measurePreserving_transpose ι (Fin n) (gaussianReal 0 1)).comp
    (measurePreserving_pi _ _ (fun _ => standardCoords n))

theorem measurePreserving_rawCoord (ι : Type) [Fintype ι] (n : ℕ) :
    MeasurePreserving rawCoord (rawLaw (ι := ι) (standard n))
      (Measure.pi fun _ : Fin n => rawLetterLaw ι) :=
  pairCoords (pairCoords (relayCoords ι n) (standardCoords n))
    (pairCoords (standardCoords n) (relayCoords ι n))

theorem measurePreserving_letter (ι : Type) [Fintype ι] (n : ℕ) :
    MeasurePreserving letter (blockLetterLaw ι n) (Measure.pi fun _ : Fin n => letterLaw ι) :=
  pairCoords (measurePreserving_rawCoord ι n) (relayCoords ι n)

end Networks.NoisyTrajectory
