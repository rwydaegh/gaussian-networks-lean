import Networks.AbstractLower

/-! Give the estimator the network and an exact symbolic expression for
the cut-set value. A single fixed finite alphabet suffices at unit ceiling. -/
noncomputable section
namespace Networks.GapSelected
open GapCore GapScale GapAugEncode Capacity

def CannotEstimateWithFormula (power : PowerConstraint) (allowed : Network → Prop)
    (tolerance : Network → ℝ) : Prop :=
  ¬ ∃ estimate : Network × CutExpression →. QCode, Partrec estimate ∧
    ∀ d x, allowed d → x.bits = cutSetNats d / Real.log 2 →
      ∃ q ∈ estimate (d,x), |(q.val : ℝ) - capacityNatsFor power d / Real.log 2| ≤ tolerance d

variable {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D) (g : Gates a F.defect)

theorem formula_at (power : PowerConstraint) (hL : 1 < L)
    (hcut : CutAgreement F a g) {b : ℚ} (hb : 0 < b)
    (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2))
    (A : Ceiling) (allowed : Network → Prop) (hvalid : ∀ e, allowed (build F A a g e))
    (tolerance : Network → ℝ)
    (ht : ∀ d, tolerance d ≤ (b:ℝ) * (scale (nodeCount d) (A.G (nodeCount d)) : ℝ)) :
    CannotEstimateWithFormula power allowed tolerance := by
  obtain ⟨h0,hh0⟩ := QCode.surjective_val (g.gain false)
  obtain ⟨h1,hh1⟩ := QCode.surjective_val (g.gain true)
  let x (e : ℕ) : CutExpression := (pairCount F A e,h0,h1)
  have hx : Computable x := (pairCount_comp F A).pair (.const _)
  have hxval (e : ℕ) : (x e).bits = cutSetNats (build F A a g e) / Real.log 2 := by
    change _ = (decodeFull (build F A a g e)).cutSetBits
    rw [cutSetBits_expression F a g (by omega) A e]
    simp only [x,CutExpression.bits,hh0,hh1]
  have hL0 : 0 < L := by omega
  have hc : Computable (fun e => nodeCount (build F A a g e)) :=
    (funext (build_nodes F A a g hL0)) ▸ N_comp F A
  obtain ⟨q,hq,hfast⟩ := name F A a g
  rintro ⟨estimate,he,hacc⟩
  apply GapDecision.no_gain_scale_approximation
    (nodeCount := fun p : Network × CutExpression => nodeCount p.1)
    (allowed := fun p => allowed p.1 ∧ p.2.bits = cutSetNats p.1 / Real.log 2)
    (capacityNats := fun p => capacityNatsFor power p.1) (benchmarkNats := fun p => cutSetNats p.1)
    ((build_comp F A a g).pair hx) (fun e => ⟨hvalid e,hxval e⟩) A.effective A.positive hc
    (fun _ => Nat.succ_pos _) hb hbγ hq _ (encoded_yes F a g A power hL hcut)
    (encoded_no F a g A power hL0 hcut)
  · refine ⟨estimate,he,?_⟩
    rintro ⟨d,y⟩ ⟨hd,hy⟩
    obtain ⟨z,hz,herr⟩ := hacc d y hd hy
    exact ⟨z,hz,herr.trans (ht d)⟩
  · intro e j
    rw [hcut A e]
    exact hfast e j

def FormulaLower (b : ℚ) : Prop :=
  ∃ P : Finset ℚ, (∀ q ∈ P, DyadicGain q ∧ |q| ≤ 1) ∧ ∀ power : PowerConstraint,
    (∀ A : Ceiling, CannotEstimateWithFormula power (Eligible A.G A.lower)
      (fun d => (b:ℝ) * (scale (nodeCount d) (A.G (nodeCount d)) : ℝ))) ∧
    (∀ lower : ℕ, CannotEstimateWithFormula power (fun d => lower ≤ nodeCount d)
      (fun d => (b:ℝ) * (nodeCount d:ℝ))) ∧
    ∀ lower : ℕ, CannotEstimateWithFormula power
      (fun d => lower ≤ nodeCount d ∧ InPalette P d)
      (fun d => (b:ℝ) * Real.logb 2 (nodeCount d))

theorem formula_lower (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ} (hb : 0 < b)
    (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) : FormulaLower b := by
  have hL0 : 0 < L := by omega
  obtain ⟨P,hP,hF⟩ := fixed_palette F a g hL0
  refine ⟨P,hP,fun power => ?_⟩
  have h := formula_at F a g power hL hcut hb hbγ
  refine ⟨fun A => h A _ (build_eligible F A a g hL0) _ (fun _ => le_rfl), ?_, ?_⟩
  · intro lower
    exact h (exponential lower) _ (fun e => (build_eligible F (exponential lower) a g hL0 e).1)
      _ (fun d => by simp [exponential,scale_exp])
  · intro lower
    let A : Ceiling := ⟨fun _ => 1, Computable.const 1, fun _ => le_rfl, lower⟩
    exact h A _ (fun e => ⟨(build_eligible F A a g hL0 e).1,hF A (fun _ => rfl) e⟩)
      _ (fun d => mul_le_mul_of_nonneg_left (log_lower _ (show 0 < nodeCount d by
        unfold nodeCount; omega)) (by exact_mod_cast hb.le))

end Networks.GapSelected

#print axioms Networks.GapSelected.formula_lower

