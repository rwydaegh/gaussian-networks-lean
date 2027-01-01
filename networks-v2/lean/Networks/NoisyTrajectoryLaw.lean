import Networks.NoisyTrajectoryBook
import Networks.NoisyTrajectoryCover

/-! Compare the decoder input along the true path, for every measurable
event, with independent blocks of the target test channel. -/

noncomputable section

namespace Networks.NoisyTrajectory

open Letters.Channel MeasureTheory NoisyCode NoisyPacking
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {n b m : ℕ}
    (H : FullRelayChannel ι) (T : Rule ι b n) (a : Fin (m+1))

abbrev Description (ι : Type) (n : ℕ) := Raw ι n × (ι → Space n)
abbrev Density (ι : Type) (n : ℕ) := ι → Space n × Space n × Space n → ℝ≥0∞

def input (z : Description ι n) : ScoreInput ι n :=
  (z.1.2.1, z.1.2.2, z.2, receive H z.1)

theorem measurable_input : Measurable (input (n := n) H) :=
  ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
    (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_receive H).comp measurable_fst)))

def trueInput (w : Sample L b n m) : Fin (b+1) → ScoreInput ι n :=
  (book w).candidate (sink H T a w) a (path H T a w)

def localDensity (d : Density ι n) (i : ι) (u : Raw ι n) (z : Space n) :=
  d i (u.2.2 i, observe H u i, z)

theorem measurable_localDensity {d : Density ι n} (hd : ∀ i, Measurable (d i)) (i : ι) :
    Measurable (Function.uncurry (localDensity H d i)) :=
  (hd i).comp (((measurable_pi_apply i).comp
    (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
    (((measurable_observe H i).comp measurable_fst).prodMk measurable_snd))

def output (L : ι → ℕ) (d : Density ι n) (c : ι → ℝ≥0∞) :
    Raw ι n × Proposals L n → ScoreInput ι n :=
  input H ∘ actual (L := fun i => L i + 1) (fun _ => 0) (localDensity H d) c

theorem measurable_output {d : Density ι n} (hd : ∀ i, Measurable (d i)) (c : ι → ℝ≥0∞) :
    Measurable (output H L d c) :=
  (measurable_input H).comp (measurable_actual _ _ _ (measurable_localDensity H hd))

variable {d : Density ι n} {c : ι → ℝ≥0∞}

theorem trueInput_eq
    (hmark : ∀ j i, T.mark j i = rejectionMark (density := fun _ => d) (fun _ => c) j i)
    (w : Sample L b n m) (j : Fin (b+1)) :
    trueInput H T a w j =
      output H L d c (readBlock a (previous (path H T a w) j) (w j)) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i
  change (book w).reproduction j i (previous (path H T a w) j i) (path H T a w j i) = _
  rw [path_eq H T a w j]
  unfold step
  rw [hmark j i]
  rfl

theorem measurable_trueInput
    (hd : ∀ i, Measurable (d i))
    (hmark : ∀ j i, T.mark j i = rejectionMark (density := fun _ => d) (fun _ => c) j i) :
    Measurable (trueInput (L := L) H T a) := by
  refine Measurable.of_eval fun j => ?_
  simp_rw [trueInput_eq H T a hmark _ j]
  exact (measurable_output H hd c).comp (measurable_address (L := L) H T a j)

variable (P : Measure (Space n)) (Q R : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)] [∀ i, IsProbabilityMeasure (R i)]
    (g : ι → Raw ι n → Space n → Space n)

def target : Measure (ScoreInput ι n) :=
  ((rawLaw P).prod (Measure.pi R)).map (input H ∘ ideal g)

theorem target_probability (hg : ∀ i, Measurable (Function.uncurry (g i))) :
    IsProbabilityMeasure (target H P R g) := by
  constructor
  unfold target
  rw [Measure.map_apply ((measurable_input H).comp (measurable_ideal g hg)) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The likelihood identity is conditional on the transmitted words and
the physical noises of this block. -/
theorem one_block_le
    (hd : ∀ i, Measurable (d i)) (hc : ∀ i, 1 ≤ c i) (hf : ∀ i, c i ≠ ∞)
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hlaw : ∀ i, ∀ᵐ w ∂rawLaw P, (R i).map (g i w) = (Q i).withDensity (localDensity H d i w))
    (k : Row L) {s : Set (ScoreInput ι n)} (hs : MeasurableSet s) :
    (blockLaw L m P Q) ((output H L d c ∘ readBlock a k) ⁻¹' s) ≤
      target H P R g s + coverError (rawLaw P) R (localDensity H d) c g (fun i => L i + 1) := by
  rw [Set.preimage_comp, (measurePreserving_readBlock P Q a k).measure_preimage
    (measurable_output H hd c hs).nullMeasurableSet, target,
    Measure.map_apply ((measurable_input H).comp (measurable_ideal g hg)) hs]
  exact relays_le (rawLaw P) Q R (L := fun i => L i + 1) (fun _ => 0)
    (localDensity H d) c g (measurable_localDensity H hd) hc hf hg hlaw (measurable_input H hs)

/-- Uniform event comparison for the decoder input across all blocks.
No independence between labels chosen in different blocks is required. -/
theorem trueInput_le
    (hd : ∀ i, Measurable (d i)) (hc : ∀ i, 1 ≤ c i) (hf : ∀ i, c i ≠ ∞)
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hlaw : ∀ i, ∀ᵐ w ∂rawLaw P, (R i).map (g i w) = (Q i).withDensity (localDensity H d i w))
    (hmark : ∀ j i, T.mark j i = rejectionMark (density := fun _ => d) (fun _ => c) j i)
    {A : Set (Fin (b+1) → ScoreInput ι n)} (hA : MeasurableSet A) :
    sampleLaw L b m P Q (trueInput H T a ⁻¹' A) ≤
      (Measure.pi fun _ : Fin (b+1) => target H P R g) A +
      (↑(b+1 : ℕ) : ℝ≥0∞) * coverError (rawLaw P) R (localDensity H d) c g (fun i => L i + 1) := by
  have ht := target_probability H P R g hg
  have he : trueInput (L := L) H T a =
      fun w j => output H L d c (readBlock a (previous (path H T a w) j) (w j)) :=
    funext fun w => funext (trueInput_eq H T a hmark w)
  rw [he]
  refine blocks_le (blockLaw L m P Q) (target H P R g)
    (fun w => previous (path H T a w)) (fun _ => 0)
    (fun j k z => step H T j (readBlock a k z)) (fun _ => rfl) ?_
    (fun _ k => output H L d c ∘ readBlock a k) ?_ _ ?_ hA
  · intro w j
    rw [previous_succ]
    exact path_eq H T a w j.castSucc
  · have hm := measurable_trueInput (L := L) H T a hd hmark
    rw [he] at hm
    exact hm
  · intro j k s hs
    exact one_block_le H a P Q R g hd hc hf hg hlaw k hs

end Networks.NoisyTrajectory
