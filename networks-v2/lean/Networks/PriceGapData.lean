import Networks.GapEligible
import Networks.HeatInterface
import Networks.PriceGapMargins

/-! Parameters shared by all instances with a common slot count and
degree bound. The upper estimate uses ordinary nats, so edgeBudget
compares two doubled prices. -/

noncomputable section

namespace Networks.PriceGap

open GapCore

structure Data (L D : ℕ) where
  links : Links
  η : ℝ
  κ : ℝ
  K : ℝ
  η_pos : 0 < η
  edgeBudget : 3 * η ≤ κ
  price_nonneg : 0 ≤ K
  rateBounds : ∀ b, 0 < pairedTarget (T := Fin L) links b ∧
    pairedTarget (T := Fin L) links b < Real.log 2 / 2
  dyadic : DyadicLinks links
  unit : links.noise ≤ 1 ∧ links.weak ≤ 1 ∧ links.edge ≤ 1 ∧ links.a ≤ 1 ∧ links.b ≤ 1
  comparison : ∀ {J : Type} [Fintype J] [DecidableEq J] (E : EdgeSet J (Fin L)),
    Heat.Bounded D E → FiniteComparison (channel E links) E
      (coreTarget (J := J) (T := Fin L) links) η κ K
  cutMargins : ∀ {J : Type} [Fintype J] [DecidableEq J] (E : EdgeSet J (Fin L)),
    Heat.Bounded D E → CutMargins E links

end Networks.PriceGap
