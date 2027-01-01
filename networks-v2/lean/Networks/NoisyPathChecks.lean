import Networks.NoisyPathEndpoint
import Networks.NoisyCodeLaw

/-! Block energy checks for the true trajectory of an unrestricted book. -/

noncomputable section

namespace Networks.NoisyPath

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode
open scoped ENNReal

variable {ι : Type} {L : ι → ℕ} {b n m : ℕ}

def budget (b n : ℕ) : ℝ := (n : ℝ) * (1 + 1 / ((b : ℝ) + 1))

def powerOK (b : ℕ) (x : ScoreInput ι n) : Prop :=
  ‖x.1‖ ^ 2 ≤ budget b n ∧ ∀ i, ‖x.2.1 i‖ ^ 2 ≤ budget b n

theorem budget_sum (b n : ℕ) :
    (∑ _j : Fin (b+1), budget b n) = (((b+2)*n : ℕ) : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, budget]
  push_cast
  field_simp
  ring

variable [Fintype ι]

theorem measurableSet_powerOK (b : ℕ) : MeasurableSet {x : ScoreInput ι n | powerOK b x} := by
  change MeasurableSet ({x : ScoreInput ι n | ‖x.1‖ ^ 2 ≤ budget b n} ∩
    {x : ScoreInput ι n | ∀ i, ‖x.2.1 i‖ ^ 2 ≤ budget b n})
  rw [Set.ofPred_forall]
  exact (measurableSet_le (measurable_fst.norm.pow_const 2) measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_le
      (((measurable_pi_apply i).comp measurable_snd.fst).norm.pow_const 2) measurable_const)

/-- At the true path, passing the energy checks and the decoder checks
suffices for the nominal scalar code to avoid its charged event. -/
theorem not_bad (B : Book ι L b n m) (T : Rule ι b n) (H : FullRelayChannel ι)
    (w : BlockSample ι b n m)
    (htrue : B.passes T (B.simReceive T H w) w.1 (B.simPath T H w))
    (hpow : ∀ j, powerOK b (B.candidate (B.simReceive T H w) w.1 (B.simPath T H w) j))
    (hwrong : ∀ a ≠ w.1, ¬ B.qualifies T (B.simReceive T H w) a) :
    B.packSample T w ∉ bad (B.code T) H (((b+2)*n : ℕ) : ℝ) := by
  have hd := B.decodeBlocks_eq_of_unique T ⟨_, htrue⟩ hwrong
  have hs : ‖(B.code T).send w.1‖ ^ 2 ≤ (((b+2)*n : ℕ) : ℝ) := by
    change ‖packBlock (fun j => B.source j w.1)‖ ^ 2 ≤ _
    rw [packBlock, Letters.Operational.norm_flatten_sq, ← budget_sum]
    exact Finset.sum_le_sum fun j _ => (hpow j).1
  have hr (i : ι) : ‖H.toRelayChannel.transmit (B.code T) i (B.packSample T w).1‖ ^ 2 ≤
      (((b+2)*n : ℕ) : ℝ) := by
    let x := H.toRelayChannel.transmit (B.code T) i (B.packSample T w).1
    have he : ‖x‖ ^ 2 = ∑ j : Fin (b+1), ‖splitBlock (n := n) j x‖ ^ 2 := by
      simpa only [packBlock_splitBlock] using
        (show ‖packBlock (fun j : Fin (b+1) => splitBlock (n := n) j x)‖ ^ 2 =
          ∑ j, ‖splitBlock (n := n) j x‖ ^ 2 from Letters.Operational.norm_flatten_sq _)
    rw [he, ← budget_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold x
    rw [B.operational_transmit T H w]
    exact (hpow j).2 i
  rintro (he | h | ⟨i, hi⟩)
  · exact he ((B.operational_decode T H w).trans hd)
  · exact h.not_ge hs
  · exact hi.not_ge (hr i)

end Networks.NoisyPath
