import Networks.HeatReplacePointwise
import Networks.HeatReplacePairLaws
import Networks.HeatFlowComplete
import Networks.HeatCrossLocal
import Networks.HeatFaint
import Networks.HeatFinalReduction

/-! A common constant for all six terms of the Gaussian replacement.
The coefficient is independent of the graph, inputs, contacts and dimension. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete CoreScore Lupin Set

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    {X : Experiment V n Δ ε l T} {i : V} {C : ℝ}

def pairingCost (Δ : ℕ) (C : ℝ) : ℝ :=
  (24 * C + 8) + 41760 * ((Δ : ℝ) + 2) +
    4 * Real.sqrt (24 * C + 8) + 2 + 4 * Real.sqrt (72 * C + 60) +
    4 * (1 + Real.sqrt (12 * C)) + Real.sqrt (384 * C)

theorem pairingCost_nonneg (Δ : ℕ) (hC : 0 ≤ C) : 0 ≤ pairingCost Δ C := by
  unfold pairingCost
  positivity

theorem ceil_copies (he : 0 < ε) (he₁ : ε ≤ 1) :
    (⌈1 / ε⌉₊ : ℝ) ≤ 2 / ε := by
  have hh : 1 ≤ 1 / ε := (one_le_div he).mpr he₁
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ε)).le.trans (by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
    exact add_le_add le_rfl hh)

namespace Pair

variable (P : Pair X i C)

set_option maxHeartbeats 600000 in
theorem pointwise_of_six (hC : 0 ≤ C) (α β u : ℝ)
    (hu : u ∈ Icc 0 ((1 / 100) * physicalT l)) :
    let t := physicalT l
    let a := t / ε
    let F := X.Fstar i
    let D := X.D i
    let j := (X.vertex i α β).j u
    let Z := Real.sqrt (ε * t * F * j)
    let h := 1 + Real.sqrt (j / F)
    let m : ℝ := ⌈1 / ε⌉₊
    ∀ z₀ z₂ zmean zhigh zchange zlow : ℝ,
      (∫ z, scorePairing X.q (X.A i) (replacementNoise (physicalR l) t (X.Z i) u) z
        ∂P.padded u) = z₀ + z₂ + zmean + zhigh + zchange + zlow →
      z₀ ≤ (41760 * ((Δ : ℝ) + 2)) * (ε * F + Z) →
      z₂ ≤ (4 * a) * Real.sqrt ((24 * C + 8) * (ε * F)) * Real.sqrt j →
      zmean ≤ 2 * (ε * F) →
      zhigh ≤ (4 * Real.sqrt (72 * C + 60)) * (Real.sqrt (ε ^ 2 * F) * Real.sqrt (a * j)) →
      zchange ≤ (4 * (1 + Real.sqrt (12 * C))) *
        (Real.sqrt (a * D) * (Real.sqrt (a * j) + h * Real.sqrt (ε * F))) →
      zlow ≤ Real.sqrt (384 * C) * (Real.sqrt (ε * F) *
        Real.sqrt (a * ε * j + h ^ 2 * a * (m * D))) →
      (X.vertex i α β).V u - (X.vertex i α β).U u ≤
        (20 * pairingCost Δ C) * (ε * F + Z) := by
  intro t a F D j Z h m z₀ z₂ zmean zhigh zchange zlow hsplit hz₀ hz₂ hm hh hc hl
  have hε := X.reg.eps_pos
  have ht : 0 ≤ t := X.reg.links.t_pos.le
  have hF : 0 ≤ F := X.Fstar_nonneg i
  have hj : 0 ≤ j := (X.paths i α β).jnonneg u hu
  have ha : 0 ≤ a := div_nonneg ht hε.le
  have hz : 0 ≤ Z := Real.sqrt_nonneg _
  have hh0 : 0 ≤ h := by unfold h; positivity
  have hs : 0 ≤ (Δ : ℝ) := Nat.cast_nonneg _
  have h₁ := Real.sqrt_nonneg (24 * C + 8)
  have h₂ := Real.sqrt_nonneg (72 * C + 60)
  have h₃ := Real.sqrt_nonneg (12 * C)
  have h₄ := Real.sqrt_nonneg (384 * C)
  have hg : z₂ ≤ (4 * Real.sqrt (24 * C + 8)) * (a * Real.sqrt (ε * F * j)) := by
    refine hz₂.trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 24 * C + 8),
      Real.sqrt_mul (by positivity : 0 ≤ ε * F) j]
    ring
  obtain ⟨hlaw,hrlaw,hcost⟩ := P.paddedMarginals hu.1
  refine pointwise_of_coupling X i α β u hu.1 (pairingCost_nonneg Δ hC)
    (m := m) (Nat.cast_nonneg _) (ceil_copies hε X.reg.eps_one) (X.F_nonneg i)
    (P.padded u) hlaw hrlaw z₀ z₂ zmean zhigh zchange zlow hj hsplit ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hcost.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hs,h₁,h₂,h₃,h₄]) (mul_nonneg hε.le hF))
  · exact hz₀.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,h₁,h₂,h₃,h₄]) (by positivity))
  · exact hg.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,hs,h₂,h₃,h₄]) (by positivity))
  · exact hm.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,hs,h₁,h₂,h₃,h₄]) (by positivity))
  · exact hh.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,hs,h₁,h₃,h₄]) (by positivity))
  · exact hc.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,hs,h₁,h₂,h₄]) (by positivity))
  · rw [← mul_assoc (h ^ 2 * a) m D] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by
      unfold pairingCost; linarith only [hC,hs,h₁,h₂,h₃]) (by positivity))

end Pair
end Networks.HeatReplace
