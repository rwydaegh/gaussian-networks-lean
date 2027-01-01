import Networks.GapCutAgreement

/-! Capacity and cut-set equality is undecidable under the fixed
additive separation appearing in the approximation theorem. -/

noncomputable section

namespace Networks.GapSelected

open GapCore GapScale Capacity

/-- The nonzero tolerance is in bits per channel use. -/
def PromiseFor (power : PowerConstraint) (b : ℚ) (A : Ceiling) (d : GapAugEncode.Network) : Prop :=
  Eligible A.G A.lower d ∧
    (capacityNatsFor power d = cutSetNats d ∨
      capacityNatsFor power d / Real.log 2 ≤ cutSetNats d / Real.log 2 - 3 * (b : ℝ) *
        (scale (GapAugEncode.nodeCount d) (A.G (GapAugEncode.nodeCount d)) : ℝ))

/-- Absolute tolerance and undecidability of the cut-set equality promise. -/
def PromisedObstructionFor (power : PowerConstraint) (b : ℚ) : Prop :=
  ∀ A : Ceiling, ¬ GapOracle.HasSaturationDecider (PromiseFor power b A) (capacityNatsFor power) cutSetNats

abbrev Promise := PromiseFor .expected
abbrev PromisedObstruction := PromisedObstructionFor .expected

/-- Terms describing the ordinary cut-set bound of a selected network.
They record a multiplicity and two dyadic gains. -/
abbrev CutExpression := ℕ × QCode × QCode

def CutExpression.bits (x : CutExpression) : ℝ :=
  (x.1 : ℝ) * ((Gap.gateRate (x.2.1.val : ℝ) + Gap.gateRate (x.2.2.val : ℝ)) / Real.log 2)

/-- Even a finite exact expression supplied along with the network cannot
make the promised cut-set equality decision computable. -/
def ExpressionObstructionFor (power : PowerConstraint) (b : ℚ) : Prop :=
  ∀ A : Ceiling, ¬ ∃ test : GapAugEncode.Network × CutExpression →. Bool, Partrec test ∧
    ∀ d x, PromiseFor power b A d → x.bits = cutSetNats d / Real.log 2 →
      ∃ flag ∈ test (d,x), (flag = true ↔ capacityNatsFor power d = cutSetNats d)

variable {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D) (g : Gates a F.defect)

theorem promise_obstructions (power : PowerConstraint) (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    PromisedObstructionFor power b ∧ ExpressionObstructionFor power b := by
  have hw (A : Ceiling) :
      (∀ e, PromiseFor power b A (build F A a g e)) ∧
      (∀ e, ¬ Halts e → capacityNatsFor power (build F A a g e) < cutSetNats (build F A a g e)) := by
    have hL0 : 0 < L := by omega
    have hz : (0 : ℝ) < b := by exact_mod_cast hb
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have high := encoded_yes F a g A power hL hcut
    let z (e : ℕ) : ℝ := scale (GapAugEncode.nodeCount (build F A a g e))
      (A.G (GapAugEncode.nodeCount (build F A a g e)))
    have hp (e : ℕ) : 0 < z e := by
      have hs : 0 < GapAugEncode.nodeCount (build F A a g e) := by
        change 0 < (build F A a g e).1 + 2
        omega
      dsimp only [z]
      exact_mod_cast scale_pos hs (A.positive (GapAugEncode.nodeCount (build F A a g e)))
    have low (e : ℕ) (he : ¬ Halts e) : capacityNatsFor power (build F A a g e) / Real.log 2 ≤
        cutSetNats (build F A a g e) / Real.log 2 - 3 * (b : ℝ) * z e := by
      have hn := encoded_no F a g A power hL0 hcut e he
      change _ ≤ _ - augmentationGap a F.defect * z e / 32 at hn
      rw [le_sub_iff_add_le, ← mul_div_cancel_right₀ (3 * (b : ℝ) * z e) hlog.ne',
        ← add_div, div_le_div_iff_of_pos_right hlog]
      have hb' := (lt_div_iff₀ (show 0 < 96 * Real.log 2 by positivity)).mp hbγ
      nlinarith only [hn, mul_lt_mul_of_pos_right hb' (hp e)]
    have hl (e : ℕ) (he : ¬ Halts e) : capacityNatsFor power (build F A a g e) < cutSetNats (build F A a g e) := by
      apply (div_lt_div_iff_of_pos_right hlog).mp
      refine (low e he).trans_lt ?_
      have : 0 < 3 * (b : ℝ) * z e := by have := hp e; positivity
      linarith
    refine ⟨?_,hl⟩
    intro e
    refine ⟨build_eligible F A a g hL0 e,?_⟩
    by_cases he : Halts e
    · exact Or.inl (high e he)
    · exact Or.inr (low e he)
  constructor <;> intro A
  · obtain ⟨q,hq,hfast⟩ := name F A a g
    refine GapOracle.no_saturation_decider (build_comp F A a g) (hw A).1 hq ?_
      (encoded_yes F a g A power hL hcut) (hw A).2
    intro e j
    rw [hcut A e]
    exact hfast e j
  · obtain ⟨h0,hh0⟩ := QCode.surjective_val (g.gain false)
    obtain ⟨h1,hh1⟩ := QCode.surjective_val (g.gain true)
    let x (e : ℕ) : CutExpression := (pairCount F A e,h0,h1)
    have hx : Computable x := (pairCount_comp F A).pair (.const _)
    have hxval (e : ℕ) : (x e).bits = cutSetNats (build F A a g e) / Real.log 2 := by
      change _ = (GapAugEncode.decodeFull (build F A a g e)).cutSetBits
      rw [cutSetBits_expression F a g (by omega) A e]
      simp only [x,CutExpression.bits,hh0,hh1]
    rintro ⟨test,htest,hcorrect⟩
    apply GapDecision.no_saturation_decider ((build_comp F A a g).pair hx)
      (capacity := fun d => capacityNatsFor power d.1) (benchmark := fun d => cutSetNats d.1)
      (encoded_yes F a g A power hL hcut) (hw A).2
    exact ⟨test,htest,fun e => hcorrect _ _ ((hw A).1 e) (hxval e)⟩

theorem promise_for_of_cut (power : PowerConstraint) (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    PromisedObstructionFor power b := (promise_obstructions F a g power hL hcut hb hbγ).1

theorem promise_of_cut (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    PromisedObstruction b := promise_for_of_cut F a g .expected hL hcut hb hbγ

end Networks.GapSelected
