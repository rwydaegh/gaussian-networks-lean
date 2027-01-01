import Networks.EnumCompact
import Networks.EnumCompactGraph

/-!
For any inner code the successful trajectories contain a compact set of arbitrarily
close probability. On it all relay observations, sink observations, relay words
and all their quantization labels vary continuously.
-/

noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {ι : Type} [Fintype ι] {n : ℕ}
    (H : FullRelayChannel ι) (c : RelayCode ι n)

private def records (w : c.Sample) :
    Space n × (ι → Space n) × (ι → Space n) × (ι → Fin n → ℕ → ℤ) :=
  (H.received c w,
   fun i => H.toRelayChannel.observed c i w.1,
   fun i => H.toRelayChannel.transmit c i w.1,
   fun i t k => qIndex k (H.toRelayChannel.transmit c i w.1 t))

private theorem measurable_records : Measurable (records H c) := by
  have ht (i : ι) : Measurable (fun w : c.Sample => H.toRelayChannel.transmit c i w.1) :=
    (H.toRelayChannel.measurable_transmit c i).comp measurable_fst
  have he (t : Fin n) : Measurable (fun x : Space n => x t) :=
    (measurable_pi_apply t).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  exact (H.measurable_received c).prodMk ((Measurable.of_eval fun i =>
    (H.toRelayChannel.measurable_observed c i).comp measurable_fst).prodMk
      ((Measurable.of_eval ht).prodMk (Measurable.of_eval fun i =>
        Measurable.of_eval fun t => Measurable.of_eval fun k =>
          (measurable_qIndex k).comp ((he t).comp (ht i)))))

variable [TopologicalSpace c.M] [DiscreteTopology c.M]

set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 800000 in
theorem good_compact (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set c.Sample, GoodCompact H c K ∧ 1 - H.error c - ε ≤ c.law.real K := by
  obtain ⟨K, hKs, hK, hf, hμ⟩ :=
    compact_continuity (μ := c.law) (H.measurable_failure c).compl (measurable_records H c) hε
  refine ⟨K, ⟨hK, fun w hw => not_ne_iff.mp (hKs hw), hf.fst, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact continuousOn_pi.mp hf.snd.fst i
  · intro i
    exact continuousOn_pi.mp hf.snd.snd.fst i
  · intro i t k
    exact continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hf.snd.snd.snd i) t) k
  · rwa [measureReal_compl (H.measurable_failure c), probReal_univ] at hμ

end Networks.Enum
