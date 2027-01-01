import Networks.CutConverseBlock
import Networks.CutConverseChain
import Networks.CutConverseSignal
import Networks.CutConverseAdmissible

/-! A single input law, obtained by sampling one time uniformly, gives the
cut-set converse simultaneously for every cut of a strictly causal network. -/

noncomputable section

namespace Networks

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace CutConverse

open FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (H : FullRelayChannel ι) (c : RelayCode ι n) (S : Finset ι)

def experiment (a : Trial c) := (symbols H c a, innovation c S a)

/-- Both the relay rows and the destination row agree with the physical channel,
including the direct source gain. -/
theorem observation_eq (a : Trial c) :
    out H c S a.1 a.2 = H.cutObservation S (experiment H c S a) := by
  ext j
  obtain ⟨i,rfl⟩ := (Fintype.equivFin (CutIndex.Output S)).surjective j
  rw [out_apply, cutObservation, PiLp.add_apply, H.cutSignal_apply]
  have hnoise : (experiment H c S a).2 (Fintype.equivFin _ i) =
      noise c a.2 (i.map Subtype.val) a.1 := by
    simp [experiment, innovation, rowIndex]
  rw [hnoise]
  let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj a.1
  change p (word H c S a.2 i) = _
  cases i with
  | none =>
    simp only [word, received, FullRelayChannel.signal, RelayChannel.signal,
      map_add, map_sum, map_smul, smul_eq_mul]
    rfl
  | some i =>
    simp only [word, RelayChannel.observed, map_add, map_sum, map_smul, smul_eq_mul]
    rfl

variable [NeZero n]

theorem experiment_preserving :
    MeasurePreserving (experiment H c S) (dist c) (cutLaw (H.inputLaw c) S) := by
  have hX := measurable_symbols H c
  have hZ := measurable_innovation c S
  obtain ⟨hi,hl⟩ := innovation_indep H c S
  have hXZ : IndepFun (symbols H c) (innovation c S) (dist c) :=
    hi.comp measurable_snd measurable_id
  refine ⟨hX.prodMk hZ, ?_⟩
  exact (hXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).trans
    (congrArg (Measure.prod (H.inputLaw c)) hl)

theorem one_use_bound (hp : H.average c) :
    conditionalInfo (dist c) (message c) (fun w => out H c S w.1 w.2) (prior H c S) ≤
      H.cutInformation (H.inputLaw c) S := by
  have he := experiment_preserving H c S
  have hfst : Measurable (Prod.fst : (Option ι → ℝ) × Space (Rows S) → _) :=
    measurable_fst
  have hx := (measurable_cutInput S).comp hfst
  have hr := (measurable_cutOther S).comp hfst
  have hy := H.measurable_cutObservation S
  rw [cutInformation_eq, ← conditionalInfo_comp he hx hy hr,
    show (fun w : Trial c => out H c S w.1 w.2) = H.cutObservation S ∘ experiment H c S
      from funext (observation_eq H c S)]
  let f := fun q : (({i // i ∉ S} → ℝ) × Space (cutInDim S)) × Space (Rows S) =>
    (H.cutMatrix S).toEuclideanLin q.1.2 + H.cutShift S q.1.1 + q.2
  have hf : Measurable f :=
    (((H.cutMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      measurable_fst.snd).add ((H.measurable_cutShift S).comp measurable_fst.fst)).add
        measurable_snd
  refine one_use (measurable_message c) (measurable_prior H c S) (hx.comp he.measurable)
    (hr.comp he.measurable) (measurable_innovation c S) hf (fun _ => rfl) ?_ ?_ ?_
  · refine ⟨replay c S, measurable_replay c S, ?_⟩
    funext w i
    exact (replay_eq H c S w.1 w.2 i).symm
  · exact (innovation_indep H c S).1.comp
      (measurable_fst.prodMk (((measurable_cutOther S).comp measurable_snd).prodMk
        ((measurable_cutInput S).comp measurable_snd))) measurable_id
  · rw [info_comp he hr hy]
    exact H.cutOther_info_finite (H.inputLaw_admissible c hp) S

end CutConverse

namespace FullRelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- At every positive blocklength, the mutual information at the destination
per use is bounded by the conditional information of each cut. The input law
is the same for all cuts, regardless of the choice of relay maps. -/
theorem messageInfo_le_cutInformation (hp : H.average c) (S : Finset ι) :
    ENNReal.ofReal (H.messageInfo c / (n : ℝ)) ≤ H.cutInformation (H.inputLaw c) S :=
  (CutConverse.block_bound H c S).trans (CutConverse.one_use_bound H c S hp)

end FullRelayChannel
end Networks
