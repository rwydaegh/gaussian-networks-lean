import Networks.HeatClipScore
import Networks.HeatClipTail
import Networks.HeatSpectralTrace

/-! Simultaneous clipping of two sender covariances on a bounded graph. -/

noncomputable section

namespace Networks.Heat

open Matrix
open scoped MatrixOrder BigOperators

variable {V d : Type} [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d]
variable {E : Finset (V × V)} {Δ : ℕ}

lemma outdegree_filter (hE : Bounded Δ E) (j : V) :
    ((Finset.univ.filter fun i => j ∈ incoming E i).card : ℝ) ≤ Δ := by
  have he : (Finset.univ.filter fun i => j ∈ incoming E i) = outgoing E j := by
    ext i
    simp
  rw [he]
  exact_mod_cast hE.outdegree j

omit [Fintype V] [DecidableEq V] in
/-- The two clipped covariances retain the cap on their sum. -/
theorem covariance_clipping_cap {C S : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef) :
    let C' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (C i)
    let S' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (S i)
    ∀ i, ((1 / 10 : ℝ) • 1 - (C' i + S' i)).PosSemidef := by
  dsimp only
  intro i
  rw [clipCov_pair (by norm_num : (0 : ℝ) ≤ 1 / 10) (hC i) (hS i)]
  exact spectralCap_le_identity _ _

/-- The clipped independent covariance obeys the receiver cap. -/
theorem covariance_clipping_noise_cap (hE : Bounded Δ E) {ξ κ t : ℝ}
    (hξ : 0 ≤ ξ) (hdeg : (Δ : ℝ) * ξ ≤ 1 / 10) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (ht : 0 ≤ t)
    {C S : V → Matrix d d ℝ} (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef) :
    let C' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (C i)
    let S' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (S i)
    ∀ i, ((t * (3 / 20)) • 1 - (κ * t) • (S' i + Lupin.incomingCovariance (incoming E) ξ C' i)).PosSemidef := by
  intro C' S' i
  have hbudget : κ * (1 / 10) * (1 + (Δ : ℝ) * ξ) ≤ 3 / 20 := by
    have hκq := mul_le_mul_of_nonneg_right hκ₁ (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hb := mul_le_mul hκq (show 1 + (Δ : ℝ) * ξ ≤ 11 / 10 by linarith only [hdeg])
      (show 0 ≤ 1 + (Δ : ℝ) * ξ by positivity) (by norm_num)
    linarith only [hb]
  have h := clippedNoise_cap_of_pair hE i (by norm_num) hξ hκ₀ ht hbudget
    (fun j => clipCov_posSemidef (1 / 10) ((hC j).add (hS j)) (hC j))
    (fun j => clipCov_posSemidef (1 / 10) ((hC j).add (hS j)) (hS j))
    (covariance_clipping_cap hC hS)
  simpa only [Lupin.incomingCovariance, Finset.smul_sum] using h

/-- The Gaussian score increases by at least `1/32` times the total excess
variance removed. The two interference comparisons are the Loewner bounds
for the actual and independent interference covariances. -/
theorem covariance_clipping_gain (hE : Bounded Δ E) {r t ξ κ T γ : ℝ} {c z : V → ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 1000000) (hξ : 0 ≤ ξ) (hdeg : (Δ : ℝ) * ξ ≤ 1 / 10)
    (hκ₀ : 99 / 100 ≤ κ) (hκ₁ : κ ≤ 1) (hγ₀ : 49 / 100 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr : r = 1 - γ * t) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1 / 100)
    (hc : ∀ i, |c i / r - T| ≤ t ^ 2 * T) (hz : ∀ i, |z i - T| ≤ t ^ 2 * T)
    {C S H : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (hlo : ∀ i, (H i - κ • (S i + Lupin.incomingCovariance (incoming E) ξ C i)).PosSemidef)
    (hhi : ∀ i, ((2 - κ) • (S i + Lupin.incomingCovariance (incoming E) ξ C i) - H i).PosSemidef) :
    let C' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (C i)
    let S' (i : V) := clipCov (1 / 10) ((hC i).add (hS i)) (S i)
    let w (i : V) := spectralExcess (1 / 10) ((hC i).add (hS i))
    (∑ i, Lupin.gaussianScore r (1 / (r + c i)) (1 / (1 + z i)) (C i) (S i)
      (t • spectralCap (3 / 20) (hH i))) ≤
      Lupin.draftClippedScore (incoming E) r t ξ κ c z C' S' - (1 / 32) * ∑ i, w i := by
  intro C' S' w
  let H₀ (i : V) := S i + Lupin.incomingCovariance (incoming E) ξ C i
  let H₁ (i : V) := S' i + Lupin.incomingCovariance (incoming E) ξ C' i
  let W (i : V) := w i + ξ * ∑ j ∈ incoming E i, w j
  have hq : (0 : ℝ) < 1 / 10 := by norm_num
  have hw (i : V) : 0 ≤ w i := spectralExcess_nonneg _ _
  have hW (i : V) : 0 ≤ W i :=
    add_nonneg (hw i) (mul_nonneg hξ (Finset.sum_nonneg fun j _ => hw j))
  have hC' (i : V) : (C' i).PosSemidef := clipCov_posSemidef _ _ (hC i)
  have hS' (i : V) : (S' i).PosSemidef := clipCov_posSemidef _ _ (hS i)
  have hH₀ (i : V) : (H₀ i).PosSemidef :=
    (hS i).add (Lupin.incomingCovariance_posSemidef _ hξ hC i)
  have hH₁ (i : V) : (H₁ i).PosSemidef :=
    (hS' i).add (Lupin.incomingCovariance_posSemidef _ hξ hC' i)
  have hCsplit (i : V) : HeatClip.TraceBound (C i - C' i) (3 * w i) :=
    clipCov_traceDecomposition hq ((hC i).add (hS i)) (hC i) (by simpa using hS i)
  have hSsplit (i : V) : HeatClip.TraceBound (S i - S' i) (3 * w i) :=
    clipCov_traceDecomposition hq ((hC i).add (hS i)) (hS i) (by simpa using hC i)
  have hHsplit (i : V) : HeatClip.TraceBound (H₀ i - H₁ i) (3 * W i) := by
    have hs := (HeatClip.TraceBound.sum (incoming E i) (fun j => C j - C' j)
      (fun j => 3 * w j) (fun j _ => hCsplit j)).smul hξ
    have hu := (hSsplit i).add hs
    convert hu using 1
    · simp only [H₀, H₁, Lupin.incomingCovariance, Finset.sum_sub_distrib, smul_sub]
      abel
    · simp only [W, ← Finset.mul_sum]
      ring
  have hκ : 0 ≤ κ := by linarith only [hκ₀]
  have htail (i : V) : (H i - spectralCap (3 / 20) (hH i)).trace ≤ (2 - κ) * W i := by
    have hcard : ((incoming E i).card : ℝ) ≤ Δ := by exact_mod_cast hE.indegree i
    have hd := (mul_le_mul_of_nonneg_right hcard hξ).trans hdeg
    have hbudget : (2 - κ) * (1 / 10) * (1 + ((incoming E i).card : ℝ) * ξ) ≤ 3 / 20 := by
      have hk := mul_le_mul_of_nonneg_right (show 2 - κ ≤ 101 / 100 by linarith only [hκ₀]) hq.le
      have hm := mul_le_mul hk (show 1 + ((incoming E i).card : ℝ) * ξ ≤ 11 / 10 by linarith only [hd])
        (show 0 ≤ 1 + ((incoming E i).card : ℝ) * ξ by positivity) (by norm_num)
      linarith only [hm]
    simpa only [W, w, Finset.mul_sum] using
      covarianceTail_le (incoming E i) i hC hS (hH i) hξ (by linarith only [hκ₁]) hbudget
        (by simpa only [Lupin.incomingCovariance, Finset.smul_sum] using hhi i)
  have hr₀ : 1 - t ≤ r := by
    have hh := mul_le_mul_of_nonneg_right (show γ ≤ 1 by linarith only [hγ₁]) ht
    linarith only [hr, hh]
  have hr₁ : r ≤ 1 := by
    linarith only [hr, mul_nonneg (show 0 ≤ γ by linarith only [hγ₀]) ht]
  have hsmall : (42 + 10 * (1 + ξ * (Δ : ℝ))) * t ≤ 1 / 32 := by
    have hd : ξ * (Δ : ℝ) ≤ 1 / 10 := by rwa [mul_comm]
    have hM : 42 + 10 * (1 + ξ * (Δ : ℝ)) ≤ 53 := by linarith only [hd]
    have hm := mul_le_mul_of_nonneg_right hM ht
    linarith only [hm, ht₁]
  unfold Lupin.draftClippedScore
  apply HeatClip.sum_clipping_gain (incoming E) hw hξ (outdegree_filter hE) ht hsmall
  intro i
  exact HeatClip.gaussianScore_clipping_local ht (by linarith only [ht₁]) hr₀ hr₁ (by norm_num)
    hκ hκ₁ hT₀ hT₁ (hc i) (hz i) (hC i) (hS i) (hC' i) (hH i)
    (spectralCap_posSemidef (by norm_num) (hH i)) (hH₀ i) (hH₁ i)
    (spectralCap_le_identity _ _) (spectralCap_le _ _) (hlo i)
    (clipCov_pair hq.le (hC i) (hS i)) (trace_sub_spectralCap _ _).symm (hw i) (hW i)
    (hCsplit i) (hSsplit i) (hHsplit i) (htail i)

end Networks.Heat
