import Networks.CutIndex
import Networks.NoisyGaussianExperiment

/-! Apply the Gaussian test experiment to each finite network cut. -/

noncomputable section

namespace Networks.FullRelayChannel

open Matrix
open NoisyGaussian
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev Inside (S : Finset ι) := {i : ι // i ∈ S}
private abbrev Outside (S : Finset ι) := {i : ι // i ∉ S}

def outsideGains (H : FullRelayChannel ι) (S : Finset ι) :
    Matrix (CutIndex.Output S) (Outside S) ℝ
  | none, j => (H.sink j.val : ℝ)
  | some i, j => (H.gain i.val j.val : ℝ)

def insideCutGains (H : FullRelayChannel ι) (S : Finset ι) :
    Matrix (Inside S) (CutIndex.Input S) ℝ
  | i, none => (H.source i.val : ℝ)
  | i, some j => (H.gain i.val j.val : ℝ)

def insideOtherGains (H : FullRelayChannel ι) (S : Finset ι) :
    Matrix (Inside S) (Outside S) ℝ := fun i j => H.gain i.val j.val

private abbrev indexedByFin (α : Type*) [Fintype α] : Fin (Fintype.card α) ≃ α :=
  (Fintype.equivFin α).symm

/-- The cut test law uses the actual network gains. The destination is
    the sole outside coordinate whose physical observation is kept raw. -/
def gaussianCutExperiment (H : FullRelayChannel ι) (S : Finset ι) :
    CutExperiment (Fintype.card (CutIndex.Input S)) (Fintype.card (CutIndex.Output S))
      (Fintype.card (Inside S)) (Fintype.card (Outside S)) where
  crossing := (H.realCrossing S).submatrix (indexedByFin (CutIndex.Output S))
    (indexedByFin (CutIndex.Input S))
  outsideKnown := (outsideGains H S).submatrix (indexedByFin (CutIndex.Output S))
    (indexedByFin (Outside S))
  insideFromCut := (insideCutGains H S).submatrix (indexedByFin (Inside S))
    (indexedByFin (CutIndex.Input S))
  insideFromOther := (insideOtherGains H S).submatrix (indexedByFin (Inside S))
    (indexedByFin (Outside S))
  quantized i := (indexedByFin (CutIndex.Output S) i).isSome

theorem gaussianCutExperiment_destination_raw (H : FullRelayChannel ι) (S : Finset ι) :
    (H.gaussianCutExperiment S).quantized (Fintype.equivFin (CutIndex.Output S) none) = false := by
  simp [gaussianCutExperiment]

/-- Actual Gaussian conditional information gives the single-letter cut
    score. The comparison uses the unrounded independent-input determinant. -/
theorem gaussianCutExperiment_score_lower (H : FullRelayChannel ι) (S : Finset ι) :
    Real.log (1 + H.realCrossing S * (H.realCrossing S)ᵀ).det / (2 * Real.log 2) -
      (H.nodeCount : ℝ) / 2 ≤ (H.gaussianCutExperiment S).score := by
  have hk : Fintype.card (Inside S) ≤ Fintype.card (CutIndex.Input S) := by
    rw [Fintype.card_option]
    exact Nat.le_succ _
  have h := (H.gaussianCutExperiment S).score_lower hk
  have hcount : ((Fintype.card (CutIndex.Input S) : ℕ) : ℝ) +
      (Fintype.card (CutIndex.Output S) : ℝ) = (H.nodeCount : ℝ) := by
    exact_mod_cast CutIndex.card_input_add_output S
  rw [hcount] at h
  simp only [CutUpper.gaussianBits, gaussianCutExperiment, CutIndex.det_gram_submatrix] at h
  exact h

end Networks.FullRelayChannel
