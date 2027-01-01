import Networks.AbstractScale
import Networks.CutAlgorithmComplete

/-! A single estimator works simultaneously for every gain ceiling.
Its input consists of rational gains and levels, with no bound or oracle. -/
namespace Networks.Manuscript
open GapAugEncode GapSelected Capacity

theorem scale_mono {n g h : ℕ} (hgh : g ≤ h) :
    GapScale.scale n g ≤ GapScale.scale n h :=
  min_le_min le_rfl (Nat.clog_mono_right 2 (Nat.add_le_add_left
    (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hgh 2)) 1))

def ErrorAt (estimate : Network → QCode) (d : Network) (err : ℝ) : Prop :=
  |((estimate d).val : ℝ) - (decodeFull d).averageCapacity / Real.log 2| ≤ err ∧
  |((estimate d).val : ℝ) - (decodeFull d).capacity / Real.log 2| ≤ err

theorem ErrorAt.mono {f : Network → QCode} {d : Network} {x y : ℝ}
    (h : ErrorAt f d x) (hxy : x ≤ y) : ErrorAt f d y :=
  ⟨h.1.trans hxy, h.2.trans hxy⟩

def Upper : Prop :=
  ∃ estimate : Network → QCode, Computable estimate ∧
    ∀ d : Network, ErrorAt estimate d (nodeCount d) ∧
      ((decodeFull d).gainBound 1 → ErrorAt estimate d (3 * Real.logb 2 (nodeCount d))) ∧
      ∀ G : ℕ, (decodeFull d).gainBound G → ErrorAt estimate d (GapScale.scale (nodeCount d) G)

theorem upper : Upper := by
  refine ⟨CutEffective.estimate,CutEffective.estimate_computable,fun d => ?_⟩
  have h : ErrorAt CutEffective.estimate d
      (GapScale.scale (nodeCount d) (CutEffective.gainCeiling d)) :=
    ⟨(CutEffective.estimate_correct d).2,(CutEffective.estimate_correct d).1⟩
  have hh (G : ℕ) (hg : (decodeFull d).gainBound G) :
      ErrorAt CutEffective.estimate d (GapScale.scale (nodeCount d) G) :=
    h.mono (Nat.cast_le.mpr (scale_mono ((CutEffective.gainCeiling_le d G).mpr hg)))
  exact ⟨h.mono (Nat.cast_le.mpr (min_le_left _ _)),fun hg =>
    (hh 1 hg).mono (log_upper _ (by unfold nodeCount; omega)),hh⟩

end Networks.Manuscript

#print axioms Networks.Manuscript.upper

