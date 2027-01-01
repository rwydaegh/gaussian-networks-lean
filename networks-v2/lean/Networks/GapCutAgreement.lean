import Networks.GapHardness
import Networks.GapAugCut
import Networks.GapCutCeiling

/-! The ordinary cut-set value equals the gate sum in every serialized instance. -/

noncomputable section

namespace Networks.GapSelected

open GapCore GapScale GapScaled
open scoped ENNReal

variable {L D : ℕ} (F : HardFamily L D) (a : PriceGap.Data L D) (g : Gates a F.defect)

/-- The gate benchmark is the ordinary cut-set value on both branches. -/
theorem cut_agreement (hL : 0 < L) : CutAgreement F a g := by
  intro A e
  let C := channel (graph F A e) a.links
  let h : UserIndex F A e → ℚ := g.ofUser
  let U := GapAugCut.full C h (focus F A hL e) (m F A e) (p F A e)
  have hU : (network F A a g hL e).withDirect 0 = U := rfl
  have hh (i : UserIndex F A e) : |(h i : ℝ)| ≤ 1 := by
    exact_mod_cast g.abs_le_one i.2
  have hB := bounded_copies (B := Fin (r F A e)) (F.degree e)
  have hprice := a.cutMargins (graph F A e) hB
  have hmarg : GapAugCut.CoreMargins C h Prod.snd :=
    GapAugCut.margins_of_price hprice (fun i => (g.upper i.2).le)
  have hm := selected_bank A.G A.lower (k₀ F e)
  change m F A e = 0 ∨ m F A e = bankSize (k F A e) at hm
  rw [← user_card F A e] at hm
  have hbank : m F A e = 0 ∨ 2 ^ Fintype.card (UserIndex F A e) ≤ m F A e := by
    rcases hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (by rw [hm,bankSize]; omega)
  have hc : U.cutSet = ENNReal.ofReal (GapAugCut.total h) :=
    le_antisymm (GapAugCut.cutSet_le_total C h (focus F A hL e))
      (GapAugCut.total_le_cutSet C h (focus F A hL e) Prod.snd hh hmarg hbank)
  rw [cutSetNats,full_relabel F A a g hL e,FullRelayChannel.cutSet_pullback,hU,hc,
    ENNReal.toReal_ofReal (GapAugCut.total_nonneg h)]
  rfl

/-- The cut-set value in bits is a count times a fixed logarithmic expression.
The chosen rational gains are common to every instance in the family. -/
theorem cutSetBits_expression (hL : 0 < L) (A : Ceiling) (e : ℕ) :
    (GapAugEncode.decodeFull (build F A a g e)).cutSetBits =
      (pairCount F A e : ℝ) *
        ((Gap.gateRate (g.gain false : ℝ) + Gap.gateRate (g.gain true : ℝ)) / Real.log 2) := by
  change cutSetNats (build F A a g e) / Real.log 2 = _
  rw [cut_agreement F a g hL A e]
  unfold S Gates.ofUser
  rw [benchmark_pair]
  simp only [Vertex,CliqueIndex,Fintype.card_prod,Fintype.card_fin,mul_div_assoc,pairCount]

/-- The exact cut-set expression also yields a uniform computable name. -/
theorem cutSetBits_name (hL : 0 < L) (A : Ceiling) :
    ∃ q : ℕ × ℕ → Capacity.QCode, Computable q ∧ ∀ e j,
      |((q (e,j)).val : ℝ) - (GapAugEncode.decodeFull (build F A a g e)).cutSetBits| ≤ (1/2 : ℝ)^j := by
  obtain ⟨q,hq,hfast⟩ := name F A a g
  refine ⟨q,hq,fun e j => ?_⟩
  change |((q (e,j)).val : ℝ) - cutSetNats (build F A a g e) / Real.log 2| ≤ _
  rw [cut_agreement F a g hL A e]
  exact hfast e j

end Networks.GapSelected

#print axioms Networks.GapSelected.cut_agreement
