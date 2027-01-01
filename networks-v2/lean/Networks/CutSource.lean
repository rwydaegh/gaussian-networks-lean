import Networks.CutSourceGaussian
import Networks.CutIndex

/-! The source cut for any finite acyclic scalar network with a direct link. -/

noncomputable section

namespace Networks.FullRelayChannel

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open SourceCut WithLp
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {n : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- Gains from the source to every receiver, including the sink. -/
def sourceGainVector : EuclideanSpace ℝ (Option ι) :=
  toLp 2 (fun i => i.elim (H.direct : ℝ) (fun j => (H.source j : ℝ)))

/-- The source-cut bound in nats per channel use. -/
def sourceCutNats : ℝ := Real.log (1 + ‖H.sourceGainVector‖ ^ 2) / 2

theorem sourceGainVector_norm_sq :
    ‖H.sourceGainVector‖ ^ 2 = (H.direct : ℝ) ^ 2 + ∑ i, (H.source i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option]
  rfl

private def sourceFree : RelayChannel ι :=
  { H.toRelayChannel with source := fun _ => 0 }

private def cutSample (w : c.Sample) : c.M × (Option ι → Space n) :=
  (w.1.1, joinRows (w.1.2, w.2))

private theorem measurePreserving_cutSample :
    MeasurePreserving (cutSample c) c.law
      ((Letters.Fano.uniform c.M).prod (receiverNoise (Option ι) n)) :=
  ((MeasurePreserving.id (Letters.Fano.uniform c.M)).prod measurePreserving_joinRows).comp
    (measurePreserving_prodAssoc _ _ _)

/-- Evaluate the relay circuit with the source contributions already
included in the receiver words. -/
private def replay (y : Option ι → Space n) : Space n :=
  y none + H.sourceFree.signal c (Classical.choice inferInstance, fun i => y (some i))

private theorem measurable_replay : Measurable (H.replay c) :=
  (measurable_pi_apply none).add (H.sourceFree.measurable_signal c |>.comp
    (measurable_const.prodMk (Measurable.of_eval fun i => measurable_pi_apply (some i))))

private theorem replay_transmit (w : c.Sample) (i : ι) :
    H.sourceFree.transmit c i (Classical.choice inferInstance,
      fun j => sourceRows H.sourceGainVector c.send (cutSample c w) (some j)) =
      H.toRelayChannel.transmit c i w.1 := by
  induction i using WellFounded.induction (measure H.level).wf with
  | h i ih =>
    rw [H.sourceFree.transmit_eq, H.toRelayChannel.transmit_eq]
    congr 1
    have hh : (∑ j, (H.sourceFree.gain i j : ℝ) • H.sourceFree.transmit c j
        (Classical.choice inferInstance,
          fun k => sourceRows H.sourceGainVector c.send (cutSample c w) (some k))) =
        ∑ j, (H.gain i j : ℝ) • H.toRelayChannel.transmit c j w.1 := by
      apply Finset.sum_congr rfl
      intro j _
      change (H.gain i j : ℝ) • _ = (H.gain i j : ℝ) • _
      by_cases hg : H.gain i j = 0
      · simp [hg]
      rw [ih j (H.acyclic i j hg)]
    simp only [RelayChannel.observed, hh]
    change (0 : ℝ) • c.send (Classical.choice inferInstance) + _ +
      ((H.source i : ℝ) • c.send w.1.1 + w.1.2 i) = _
    rw [zero_smul, zero_add]
    abel

private theorem replay_cut (w : c.Sample) :
    H.replay c (sourceRows H.sourceGainVector c.send (cutSample c w)) = H.received c w := by
  unfold replay received signal RelayChannel.signal
  simp_rw [H.replay_transmit]
  change ((H.direct : ℝ) • c.send w.1.1 + w.2) + _ =
    (H.direct : ℝ) • c.send w.1.1 + _ + w.2
  abel

private theorem messageInfo_eq_info :
    H.messageInfo c = (info c.law (fun w => w.1.1) (H.received c)).toReal := by
  simp only [messageInfo, messageOutput, info,
    Measure.fst_map_prodMk measurable_fst.fst (H.measurable_received c),
    Measure.snd_map_prodMk measurable_fst.fst (H.measurable_received c)]

/-- The actual sink mutual information per use is bounded by the source cut. -/
theorem messageInfo_per_use_le_sourceCut (hn : 0 < n) (hp : H.average c) :
    H.messageInfo c / (n : ℝ) ≤ H.sourceCutNats := by
  let ν := Letters.Fano.uniform c.M
  let μ := ν.prod (receiverNoise (Option ι) n)
  let Y := sourceRows H.sourceGainVector c.send
  have hs : Measurable c.send := measurable_of_finite _
  have hm : Measurable Y := measurable_sourceRows _ hs
  have iX : Integrable (fun m => ‖c.send m‖ ^ 2) ν := Integrable.of_finite
  have hcut := sourceRows_info_bound ν H.sourceGainVector hs iX hp.1 hn
  have he : H.received c = H.replay c ∘ Y ∘ cutSample c :=
    funext fun w => (H.replay_cut c w).symm
  have hle : info c.law (fun w => w.1.1) (H.received c) ≤ info μ Prod.fst Y := by
    rw [he, show (fun w : c.Sample => w.1.1) = Prod.fst ∘ cutSample c by rfl,
      show H.replay c ∘ Y ∘ cutSample c = (H.replay c ∘ Y) ∘ cutSample c by rfl,
      info_pullback (measurePreserving_cutSample c) measurable_fst
        ((H.measurable_replay c).comp hm)]
    exact Accounting.KL.info_map_le μ measurable_fst hm (H.measurable_replay c)
  rw [H.messageInfo_eq_info]
  exact (div_le_div_of_nonneg_right (ENNReal.toReal_mono hcut.1 hle)
    (Nat.cast_nonneg _)).trans hcut.2

theorem averageAchievable_le_sourceCut {R : ℝ} (h : H.averageAchievable R) :
    R ≤ H.sourceCutNats :=
  H.averageAchievable_le
    (fun _ hn c hp => (H.fano_per_use c).trans (H.messageInfo_per_use_le_sourceCut c hn hp)) h

theorem averageAchievable_bddAbove : BddAbove {R | H.averageAchievable R} :=
  ⟨H.sourceCutNats, fun _ h => H.averageAchievable_le_sourceCut h⟩

theorem averageCapacity_le_sourceCut : H.averageCapacity ≤ H.sourceCutNats :=
  csSup_le ⟨0, H.averageAchievable_of_achievable H.zero_achievable⟩
    (fun _ h => H.averageAchievable_le_sourceCut h)

theorem capacity_le_sourceCut : H.capacity ≤ H.sourceCutNats :=
  csSup_le ⟨0, H.zero_achievable⟩
    (fun _ h => H.averageAchievable_le_sourceCut (H.averageAchievable_of_achievable h))

theorem sourceCutNats_le_size_gain {G : ℕ} (hg : H.gainBound G) :
    H.sourceCutNats ≤ Real.log (1 + (H.nodeCount : ℝ) * (G : ℝ) ^ 2) / 2 := by
  have hg' (i : Option ι) : |H.sourceGainVector i| ≤ (G : ℝ) := by
    cases i with
    | none =>
      change |(H.direct : ℝ)| ≤ _
      exact_mod_cast hg.1
    | some i =>
      change |(H.source i : ℝ)| ≤ _
      exact_mod_cast hg.2.1 i
  have hnorm : ‖H.sourceGainVector‖ ^ 2 ≤ (H.nodeCount : ℝ) * (G : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Option ι, (G : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun i _ => by
          rw [← sq_abs (H.sourceGainVector i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg' i) _)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold nodeCount CutIndex.nodeCount
        exact_mod_cast (show Fintype.card ι + 1 ≤ Fintype.card ι + 2 by omega)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right hnorm 1)) (by norm_num)

/-- Node count and maximum absolute gain bound both operational capacities
in bits per channel use. Division by `Real.log 2` converts nats to bits. -/
theorem capacities_bits_le_size_gain {G : ℕ} (hg : H.gainBound G) :
    H.capacity / Real.log 2 ≤
        Real.log (1 + (H.nodeCount : ℝ) * (G : ℝ) ^ 2) / (2 * Real.log 2) ∧
      H.averageCapacity / Real.log 2 ≤
        Real.log (1 + (H.nodeCount : ℝ) * (G : ℝ) ^ 2) / (2 * Real.log 2) := by
  rw [← div_div]
  exact ⟨div_le_div_of_nonneg_right
    (H.capacity_le_sourceCut.trans (H.sourceCutNats_le_size_gain hg)) (Real.log_nonneg (by norm_num)),
    div_le_div_of_nonneg_right
      (H.averageCapacity_le_sourceCut.trans (H.sourceCutNats_le_size_gain hg))
      (Real.log_nonneg (by norm_num))⟩

end Networks.FullRelayChannel
