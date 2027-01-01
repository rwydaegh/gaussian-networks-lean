import Networks.GapAugCutBanks
import Networks.GapAugCutLaw
import Networks.PriceGapMargins

/-! A single admissible input law gives at least the gate sum in every cut. -/

noncomputable section

namespace Networks.GapAugCut

open Gap MeasureTheory Letters.Channel
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

/-- The gate sum is a lower bound on the ordinary cut-set quantity, witnessed
by independent Gaussian symbols with the coherent pairs sharing one symbol. -/
theorem total_le_cutSet (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (kind : ι → Bool)
    (hh : ∀ i, |(h i : ℝ)| ≤ 1) (hmarg : CoreMargins C h kind)
    (hm : m = 0 ∨ 2 ^ Fintype.card ι ≤ m) :
    ENNReal.ofReal (total h) ≤ (full C h focus m p).cutSet := by
  refine le_trans (le_iInf fun S => ?_) ((full C h focus m p).cutSet_ge witness_admissible)
  have he := witness_information C h focus S
  have hl := all_cuts_le C h focus kind hh hmarg hm S
  have hfin := ((full C h focus m p).cutInformation_entropy witness_admissible S).1
  simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal (hl.trans_eq he.symm)

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- The geometric core margins imply the gate margins for every smaller gate. -/
theorem margins_of_price {E : GapCore.EdgeSet J L} {links : GapCore.Links}
    {h : GapCore.Users J L → ℚ} (hprice : PriceGap.CutMargins E links)
    (hh : ∀ i, gateRate (h i : ℝ) ≤ GapCore.target links i) :
    CoreMargins (GapCore.channel E links) h Prod.snd :=
  fun i => (hh i).trans (hprice i)

end Networks.GapAugCut
