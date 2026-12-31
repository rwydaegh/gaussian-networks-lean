import Capacity.Conclusion
import Capacity.Achieve
import Capacity.LengthProof

/-! Operational and Gaussian obstructions for a common family.
The finite-length obstruction uses a computable mesh of rational covariance
factors. No decision procedure for the theory of real closed fields is assumed. -/
noncomputable section
namespace Capacity

def PaperClaim : Prop :=
  ∃ (p : PromiseClass) (η : ℚ), 0 < η ∧
    ¬ Approximable p Channel.capacity η ∧ ¬ Approximable p Channel.gaussian η ∧
    ¬ UpperStream p Channel.capacity ∧ ¬ UpperStream p Channel.gaussian ∧
    ¬ HaltingGap.HasLengthBound p.accepts (fun i => i.channel.gaussian)
        (fun i k => i.channel.gaussianK k) (η / 2)

/-- Theorem 1 and Corollary 2 relative to the indicated inputs.
Neither achievability nor Fano's inequality is a hypothesis. -/
theorem paper_of_estimates {l : ℕ} {g : Nat.Partrec.Code → Data l} {ξ Δ : ℚ} {C δ : ℝ}
    (build : Construction l g ξ Δ C δ) (entropy : Estimates g ξ C δ) :
    PaperClaim := by
  obtain ⟨p, η, x, hη, gap⟩ := reduction build entropy
  obtain ⟨_, hc⟩ := gap Channel.capacity
    (fun H hd => ⟨H.gaussian_le_capacity hd, le_rfl⟩)
  obtain ⟨_, hg⟩ := gap Channel.gaussian
    (fun H hd => ⟨le_rfl, H.gaussian_le_capacity hd⟩)
  exact ⟨p, η, hη, hc.no_approximation, hg.no_approximation,
    hc.no_upper_enumeration, hg.no_upper_enumeration,
    no_length_bound_of_family (alphabet := p.alphabet) (w := p.w)
      (fixed := p.fixed) (c := p.cross) hg⟩

end Capacity
