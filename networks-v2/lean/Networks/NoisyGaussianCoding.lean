import Networks.NoisyTrajectoryLimit
import Networks.NoisyPackingGaussian
import Networks.NoisyScoreMoments
import Networks.NoisyPathEndpoint

/-! Operational noisy network coding with independent standard Gaussian inputs. -/

noncomputable section

namespace Networks.FullRelayChannel

open MeasureTheory NoisyCode NoisyCover NoisyPacking NoisyTrajectory Letters.Channel Filter
open scoped ENNReal Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- The strict Gaussian noisy-network-coding cut inequalities imply actual
achievability in nats per use with an energy bound on every trajectory. -/
theorem gaussian_noisy_achievable {R : ℝ} (hR : 0 ≤ R)
    (hcut : ∀ S : Finset ι, R < (H.gaussianCutExperiment S).score * Real.log 2) :
    H.achievable R := by
  let v := proposalVariance H
  let f := NoisyScore.score H
  let c (i : ι) := Real.log (v i : ℝ) / 2
  let p (S : Finset ι) := ∫ w, f S (scalarInput H w) ∂letterLaw ι
  have hc (i : ι) : 0 ≤ c i := by
    have hv : (2 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast two_le_proposalVariance H i
    exact div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hs (S : Finset ι) : R < p S - ∑ i ∈ S, c i := by
    dsimp only [p, f, c, v]
    rw [NoisyScore.integral_score H S, add_sub_cancel_right]
    have h := hcut S
    unfold NoisyGaussian.CutExperiment.score at h
    rwa [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
  obtain ⟨δ, r, q, hδ, hr₀, hr, hq, hp⟩ :=
    NoisyPath.exists_rates_of_cut_strict c p hc hs
  let t (i : ι) := (c i + r i) / 2
  have ht (i : ι) : c i < t i := by dsimp [t]; linarith [hr i]
  have htr (i : ι) : t i < r i := by dsimp [t]; linarith [hr i]
  have ht₀ (i : ι) : 0 ≤ t i := (hc i).trans (ht i).le
  have hf (S : Finset ι) : Measurable (f S) := NoisyScore.measurable_score H S
  apply NoisyPath.achievable_of_packing H hR r hδ
  intro b _
  refine ⟨NoisyTrajectory.error H b v t r f q, ?_, Eventually.of_forall fun n => ?_⟩
  · exact error_tendsto H b t r f hf q ht htr (NoisyScore.integrable_score H) hp
  · let T := rule b n v t f hf q
    let L (i : ι) := labelMax n (r i)
    let m := messageMax b n R
    have hL (i : ι) : (L i : ℝ) + 1 ≤ Real.exp ((n : ℝ) * r i) := by
      simpa only [L, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        label_card_le n (hr₀ i)
    have hM : (m : ℝ) + 1 ≤ Real.exp ((n : ℝ) * ((b : ℝ) + 1) * R) := by
      simpa only [m, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using message_card_le b n hR
    obtain ⟨B, hB⟩ := NoisyOperational.nominal_of_true_bound (L := L) (m := m)
      H T (standard n) (proposal v n) (measurable_blockScore hf)
      (normalized_score H n) (rule_tests b n v t f hf q) r R δ hr₀ hq hL hM
      (measurable_rule_input H b n v t f hf q) _ (NoisyTrajectory.error_nonneg H b n v t r f q)
      (trueBad_le H b n v t r f hf q (proposalVariance_ne_zero H) ht₀)
    refine ⟨B.code T, ?_, hB⟩
    rw [B.code_card, messageMax_add_one b n hR, Fintype.card_fin]

end Networks.FullRelayChannel
