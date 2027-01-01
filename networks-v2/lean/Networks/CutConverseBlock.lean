import Networks.CutConverseObserve
import Networks.CutConverseCausal
import Networks.CutConverseLaw

/-! The transcript on the receiving side of the cut gives a one-use
information bound at a uniformly random time. -/

noncomputable section

namespace Networks.CutConverse

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (H : FullRelayChannel ι) (c : RelayCode ι n) (S : Finset ι)

abbrev Trial (c : RelayCode ι n) := Fin n × c.Sample

abbrev dist (c : RelayCode ι n) [NeZero n] :=
  (Letters.Fano.uniform (Fin n)).prod c.law

def message (a : Trial c) := a.2.1.1

def prior (a : Trial c) := (a.1, past (out H c S) a.1 a.2)

def symbols (a : Trial c) := H.inputAt c a.1 a.2

def innovation (a : Trial c) : Space (Rows S) :=
  WithLp.toLp 2 (fun j => noise c a.2 (rowIndex S j) a.1)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_message : Measurable (message c) := measurable_snd.fst.fst

theorem measurable_prior : Measurable (prior H c S) :=
  measurable_fst.prodMk (measurable_from_prod_countable_right
    (measurable_past (measurable_out H c S)))

omit [DecidableEq ι] in
theorem measurable_symbols : Measurable (symbols H c) := H.measurable_inputAt_uncurry c

theorem measurable_innovation : Measurable (innovation c S) :=
  measurable_from_prod_countable_right fun t => measurable_noiseVec c t (rowIndex S)

theorem prior_congr (t : Fin n) (w w' : c.Sample) (hm : w.1.1 = w'.1.1)
    (hz : ∀ i s, s < t → noise c w i s = noise c w' i s) :
    prior H c S (t,w) = prior H c S (t,w') := by
  refine Prod.ext rfl ?_
  change past (out H c S) t w = past (out H c S) t w'
  funext s
  by_cases hs : s < t
  · rw [past, past, ite_eq_left hs, ite_eq_left hs]
    ext i
    obtain ⟨j,rfl⟩ := (Fintype.equivFin (CutIndex.Output S)).surjective i
    rw [out_apply, out_apply]
    have he := H.inputAt_congr c s w w' hm (fun i r hr => hz i r (lt_trans hr hs))
    let p : Space n →L[ℝ] ℝ := EuclideanSpace.proj s
    have htx (k : ι) : p (H.toRelayChannel.transmit c k w.1) =
        p (H.toRelayChannel.transmit c k w'.1) := congrFun he (some k)
    change p (word H c S w j) = p (word H c S w' j)
    cases j with
    | none =>
      have hn : p w.2 = p w'.2 := hz none s hs
      simp only [word, FullRelayChannel.received, FullRelayChannel.signal, RelayChannel.signal,
        map_add, map_sum, map_smul, hm, htx, hn]
    | some j =>
      have hn : p (w.1.2 j.val) = p (w'.1.2 j.val) := hz (some j.val) s hs
      simp only [word, RelayChannel.observed, map_add, map_sum, map_smul, hm, htx, hn]
  · simp only [past, ite_eq_right hs]

variable [NeZero n]

/-- At the random time, the current cut noise is independent of the past
transcript, the message, and the complete vector of transmitted symbols. -/
theorem innovation_indep :
    IndepFun (fun w => ((prior H c S w, message c w), symbols H c w))
      (innovation c S) (dist c) ∧
    (dist c).map (innovation c S) = stdGaussian (Space (Rows S)) := by
  let f := fun w => ((prior H c S w, message c w), symbols H c w)
  have hf : Measurable f :=
    ((measurable_prior H c S).prodMk (measurable_message c)).prodMk (measurable_symbols H c)
  have ht (t : Fin n) :
      IndepFun (fun w => f (t,w)) (fun w => innovation c S (t,w)) c.law ∧
      c.law.map (fun w => innovation c S (t,w)) = stdGaussian (Space (Rows S)) := by
    refine fresh c t (rowIndex S) (fun w => f (t,w))
      (hf.comp (measurable_const.prodMk measurable_id)) ?_
    intro w w' hm hz
    exact Prod.ext (Prod.ext (prior_congr H c S t w w' hm hz) hm)
      (H.inputAt_congr c t w w' hm hz)
  exact time_indep hf (measurable_innovation c S) (fun t => (ht t).1) (fun t => (ht t).2)

omit [DecidableEq ι] [NeZero n] in
theorem messageInfo_eq :
    H.messageInfo c = (info c.law (fun w => w.1.1) (H.received c)).toReal := by
  have hm : Measurable (fun w : c.Sample => w.1.1) := measurable_fst.fst
  unfold FullRelayChannel.messageInfo FullRelayChannel.messageOutput
  dsimp only
  rw [Measure.fst_map_prodMk hm (H.measurable_received c),
    Measure.snd_map_prodMk hm (H.measurable_received c)]
  rfl

omit [DecidableEq ι] [NeZero n] in
theorem message_law : c.law.map (fun w => w.1.1) = Letters.Fano.uniform c.M := by
  change c.law.map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, RelayCode.law,
    measurePreserving_fst.map_eq, c.message_law]

theorem block_info_le :
    ENNReal.ofReal (H.messageInfo c / (n : ℝ)) ≤
      (n : ℝ≥0∞)⁻¹ * info c.law (fun w => w.1.1) (fun w t => out H c S t w) := by
  rw [messageInfo_eq, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : 0 < (n : ℝ)),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_toReal_le.trans (received_info_le H c S)) zero_le

theorem block_bound :
    ENNReal.ofReal (H.messageInfo c / (n : ℝ)) ≤
      conditionalInfo (dist c) (message c) (fun w => out H c S w.1 w.2) (prior H c S) := by
  have hm : Measurable (fun w : c.Sample => w.1.1) := measurable_fst.fst
  exact (block_info_le H c S).trans (info_history hm (message_law c) (measurable_out H c S))

end Networks.CutConverse
