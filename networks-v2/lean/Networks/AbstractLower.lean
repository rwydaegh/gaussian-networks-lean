import Networks.AbstractScale
import Networks.GapPaper
import Networks.FixedPalette

/-! Specializations of the lower estimate. The finite dyadic palette is
chosen before the size threshold and the putative estimator. -/
noncomputable section
namespace Networks.GapSelected
open GapCore GapScale GapAugEncode

def PaletteObstruction (b : ℚ) : Prop :=
  ∃ P : Finset ℚ, (∀ q ∈ P, DyadicGain q ∧ |q| ≤ 1) ∧ ∀ lower : ℕ,
    ¬ GapOracle.HasApproximation
      (fun d => Eligible (fun _ => 1) lower d ∧ InPalette P d)
      capacityNats cutSetNats (fun d => (b:ℝ) * Real.logb 2 (nodeCount d))

theorem palette_at {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D)
    (g : Gates a F.defect) (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    PaletteObstruction b := by
  have hL0 : 0 < L := by omega
  obtain ⟨P,hP,hF⟩ := fixed_palette F a g hL0
  refine ⟨P,hP,?_⟩
  intro lower
  let A : Ceiling := ⟨fun _ => 1, Computable.const 1, fun _ => le_rfl, lower⟩
  let allowed (d : Network) := Eligible A.G lower d ∧ InPalette P d
  have valid (e : ℕ) : allowed (build F A a g e) :=
    ⟨build_eligible F A a g hL0 e,hF A (fun _ => rfl) e⟩
  have hnodes : (fun e => nodeCount (build F A a g e)) = N F A :=
    funext (build_nodes F A a g hL0)
  have hc : Computable (fun e => nodeCount (build F A a g e)) := hnodes ▸ N_comp F A
  have hn (d : Network) : 0 < nodeCount d := by unfold nodeCount; omega
  obtain ⟨q,hq,hfast⟩ := name F A a g
  rintro ⟨prog,hprog⟩
  apply GapOracle.no_gain_scale_approximation (nodeCount := nodeCount)
    (capacityNats := capacityNats) (benchmarkNats := cutSetNats)
    (build_comp F A a g) valid A.effective A.positive hc (fun e => hn _) hb hbγ hq
  · intro e j
    rw [hcut A e]
    exact hfast e j
  · exact encoded_yes F a g A .expected hL hcut
  · exact encoded_no F a g A .expected hL0 hcut
  · refine ⟨prog,fun d hd o ho => ?_⟩
    obtain ⟨z,hz,herr⟩ := hprog d hd o ho
    exact ⟨z,hz,herr.trans (mul_le_mul_of_nonneg_left (log_lower _ (hn d))
      (show 0 ≤ (b:ℝ) by exact_mod_cast hb.le))⟩

theorem both_obstructions (heat : Heat.Comparison) :
    ∃ b : ℚ, 0 < b ∧ Obstruction b ∧ PromisedObstruction b ∧ PaletteObstruction b ∧
    ∀ lower : ℕ, ¬ GapOracle.HasApproximation (fun d => lower ≤ nodeCount d)
      capacityNats cutSetNats (fun d => (b:ℝ) * (nodeCount d:ℝ)) := by
  obtain ⟨G⟩ := Game.effective
  obtain ⟨F⟩ := hardFamily_of_game G
  have hL : 1 < (33 : ℕ) := by decide
  obtain ⟨a⟩ := PriceGap.exists_data heat hL ((13+1)*(32+2)*(32+1))
  obtain ⟨g⟩ := exists_gates a F.defect_pos
  obtain ⟨b,hb,hbγ⟩ := exists_absolute_coefficient F a
  have hcut := cut_agreement F a g (by decide)
  have ho := obstruction_at F a g hL hcut hb hbγ
  exact ⟨b,hb,ho,promise_of_cut F a g hL hcut hb hbγ,
    palette_at F a g hL hcut hb hbγ,ho.linear⟩

end Networks.GapSelected

#print axioms Networks.GapSelected.both_obstructions

