import Networks.GapEligibleScaled
import Networks.GapOracle
import Networks.GapAugEncodeCutLaw

/-! From the serialized capacity dichotomy and matching cut-set value to
one approximation constant for every computable gain ceiling. -/

noncomputable section

namespace Networks.GapSelected

open GapCore GapScale Capacity

/-- The expected power bound and the bound on every code trajectory. -/
inductive PowerConstraint where
  | expected
  | trajectory

def capacityNatsFor (power : PowerConstraint) (d : GapAugEncode.Network) : ℝ :=
  match power with
  | .expected => (GapAugEncode.decodeFull d).averageCapacity
  | .trajectory => (GapAugEncode.decodeFull d).capacity

abbrev capacityNats := capacityNatsFor .expected

def cutSetNats (d : GapAugEncode.Network) : ℝ := (GapAugEncode.decodeFull d).cutSet.toReal

/-- An oracle for the input network's cut-set value can be queried at every
precision. The same coefficient serves arbitrary computable ceilings. -/
def ObstructionFor (power : PowerConstraint) (b : ℚ) : Prop :=
  ∀ A : Ceiling, ¬ GapOracle.HasApproximation (Eligible A.G A.lower) (capacityNatsFor power) cutSetNats
    (fun d => (b : ℝ) * (scale (GapAugEncode.nodeCount d) (A.G (GapAugEncode.nodeCount d)) : ℝ))

abbrev Obstruction := ObstructionFor .expected

/-- Ordinary partial-recursive estimators have to return on every eligible input. -/
def OrdinaryObstructionFor (power : PowerConstraint) (b : ℚ) : Prop :=
  ∀ A : Ceiling, ¬ ∃ estimate : GapAugEncode.Network →. QCode, Partrec estimate ∧
    ∀ d, Eligible A.G A.lower d → ∃ q ∈ estimate d,
      |(q.val : ℝ) - capacityNatsFor power d / Real.log 2| ≤
        (b : ℝ) * (scale (GapAugEncode.nodeCount d) (A.G (GapAugEncode.nodeCount d)) : ℝ)

variable {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D) (g : Gates a F.defect)

def CutAgreement : Prop := ∀ A e, cutSetNats (build F A a g e) = S F A a g e

theorem encoded_yes (A : Ceiling) (power : PowerConstraint) (hL : 1 < L)
    (hcut : CutAgreement F a g) (e : ℕ) (he : Halts e) :
    capacityNatsFor power (build F A a g e) = cutSetNats (build F A a g e) := by
  have hL0 : 0 < L := by omega
  rw [hcut A e]
  cases power
  · rw [capacityNatsFor, build_full_capacity F A a g hL0 e]
    exact (yes_both F A a g hL e he).2
  · rw [capacityNatsFor, build_peak_capacity F A a g hL0 e]
    exact (yes_both F A a g hL e he).1

theorem encoded_no (A : Ceiling) (power : PowerConstraint) (hL : 0 < L)
    (hcut : CutAgreement F a g) (e : ℕ) (he : ¬ Halts e) :
    capacityNatsFor power (build F A a g e) ≤ cutSetNats (build F A a g e) -
      augmentationGap a F.defect * (scale (GapAugEncode.nodeCount (build F A a g e))
        (A.G (GapAugEncode.nodeCount (build F A a g e))) : ℝ) / 32 := by
  rw [hcut A e,build_nodes F A a g hL e]
  cases power
  · rw [capacityNatsFor, build_full_capacity F A a g hL e]
    exact (no_both F A a g hL e he).2
  · rw [capacityNatsFor, build_peak_capacity F A a g hL e]
    exact (no_both F A a g hL e he).1

/-- The selected networks have a uniform rational error constant once
their ordinary cut-set witnesses attain the gate sum. -/
theorem obstructions_at (power : PowerConstraint) (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    ObstructionFor power b ∧ OrdinaryObstructionFor power b := by
  have hL0 : 0 < L := by omega
  have hall (A : Ceiling) := build_eligible F A a g hL0
  have hcount (A : Ceiling) : Computable (fun e => GapAugEncode.nodeCount (build F A a g e)) :=
    (funext (build_nodes F A a g hL0)) ▸ N_comp F A
  have hN (A : Ceiling) (e : ℕ) : 0 < GapAugEncode.nodeCount (build F A a g e) := by
    change 0 < (build F A a g e).1 + 2
    omega
  have hbench (A : Ceiling) : ∃ q : ℕ × ℕ → QCode, Computable q ∧ ∀ e j,
      |((q (e,j)).val : ℝ) - cutSetNats (build F A a g e) / Real.log 2| ≤ (1/2 : ℝ)^j := by
    obtain ⟨q,hq,hfast⟩ := name F A a g
    exact ⟨q,hq,fun e j => by rw [hcut A e]; exact hfast e j⟩
  constructor <;> intro A <;> obtain ⟨q,hq,hfast⟩ := hbench A
  · exact GapOracle.no_gain_scale_approximation (build_comp F A a g) (hall A) A.effective A.positive
      (hcount A) (hN A) hb hbγ hq hfast (encoded_yes F a g A power hL hcut)
      (encoded_no F a g A power hL0 hcut)
  · exact GapDecision.no_gain_scale_approximation (build_comp F A a g) (hall A) A.effective A.positive
      (hcount A) (hN A) hb hbγ hq hfast (encoded_yes F a g A power hL hcut)
      (encoded_no F a g A power hL0 hcut)

theorem obstruction_at (hL : 1 < L) (hcut : CutAgreement F a g) {b : ℚ}
    (hb : 0 < b) (hbγ : (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2)) :
    Obstruction b := (obstructions_at F a g .expected hL hcut hb hbγ).1

/-- There is a rational coefficient independent of the chosen ceiling. -/
theorem exists_absolute_coefficient : ∃ b : ℚ, 0 < b ∧
    (b : ℝ) < augmentationGap a F.defect / (96 * Real.log 2) := by
  have hγ := augmentationGap_pos a F.defect_pos
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨b,hb,hbγ⟩ := exists_rat_btwn
    (show (0 : ℝ) < augmentationGap a F.defect / (96 * Real.log 2) by positivity)
  exact ⟨b,by exact_mod_cast hb,hbγ⟩

theorem obstruction_of_cut (hL : 1 < L) (hcut : CutAgreement F a g) : ∃ b : ℚ, 0 < b ∧ Obstruction b := by
  obtain ⟨b,hb,hbγ⟩ := exists_absolute_coefficient F a
  exact ⟨b,hb,obstruction_at F a g hL hcut hb hbγ⟩

end Networks.GapSelected
