import Networks.HeatClipCore
import Networks.HeatSpectralOrdered
import Networks.HeatSpectralTrace

/-! The leakage budget in the covariance clipping step. -/

noncomputable section

namespace Networks.Lupin

open Matrix Unitary Networks.HeatClip
open scoped BigOperators MatrixOrder

variable {V d : Type} [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d]

private theorem trace_mul_le_of_bound {X H : Matrix d d ℝ} {a : ℝ}
    (hX : X.PosSemidef) (hcap : (1 - X).PosSemidef) (hH : TraceBound H a) :
    (X * H).trace ≤ a := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := hH
  have ha := trace_product_nonneg hA hcap
  have hb := trace_product_nonneg hX hB
  rw [mul_sub, mul_one, trace_sub, trace_mul_comm A X] at ha
  rw [he, mul_sub, trace_sub]
  linarith only [ha, hb, ht, hB.trace_nonneg]

private theorem trace_clipped_pair {X Xb X' Y Y' : Matrix d d ℝ} {a b : ℝ}
    (hXb : Xb.PosSemidef) (hY' : Y'.PosSemidef)
    (hXb_le : (X - Xb).PosSemidef)
    (hXb_cap : (1 - Xb).PosSemidef) (hY'_cap : (1 - Y').PosSemidef)
    (hX : TraceBound (X - X') a) (hY : TraceBound (Y - Y') b) :
    (Xb * Y).trace ≤ (X' * Y').trace + a + b := by
  have hy := trace_mul_le_of_bound hXb hXb_cap hY
  have hx := trace_mul_le_of_bound hY' hY'_cap hX
  have hb := trace_product_nonneg hXb_le hY'
  rw [mul_sub, trace_sub, trace_mul_comm Y' X, trace_mul_comm Y' X'] at hx
  rw [mul_sub, trace_sub] at hy
  rw [sub_mul, trace_sub] at hb
  linarith only [hx, hy, hb]

/-- Every neighborhood term is charged at most once to its vertex and
at most once to each of its outgoing neighbors. -/
theorem draft_baseline_budget (incoming : V → Finset V) {Δ : ℝ}
    (hOut : ∀ j, ((Finset.univ.filter fun i => j ∈ incoming i).card : ℝ) ≤ Δ)
    {b : V → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (∑ i, ∑ j ∈ insert i (incoming i), b j) ≤ (1 + Δ) * ∑ i, b i := by
  have h := sum_weighted_incoming_le incoming hb zero_le_one hOut
  simp only [one_mul] at h
  refine (Finset.sum_le_sum fun i _ => ?_).trans h
  by_cases hi : i ∈ incoming i
  · rw [Finset.insert_eq_of_mem hi]
    exact le_add_of_nonneg_left (hb i)
  · simp only [Finset.sum_insert hi, le_refl]

private theorem sum_clipped_edges (incoming : V → Finset V) {Δ : ℝ}
    (hIn : ∀ i, ((incoming i).card : ℝ) ≤ Δ)
    (hOut : ∀ j, ((Finset.univ.filter fun i => j ∈ incoming i).card : ℝ) ≤ Δ)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {C Cb C' : V → Matrix d d ℝ}
    (hCb : ∀ i, (Cb i).PosSemidef) (hC' : ∀ i, (C' i).PosSemidef)
    (hCb_le : ∀ i, (C i - Cb i).PosSemidef)
    (hCb_cap : ∀ i, (1 - Cb i).PosSemidef) (hC'_cap : ∀ i, (1 - C' i).PosSemidef)
    (hClipC : ∀ i, TraceBound (C i - C' i) (3 * w i)) :
    (∑ i, ∑ j ∈ incoming i, (Cb i * C j).trace) ≤
      edgeTrace incoming C' + (6 * Δ) * ∑ i, w i := by
  have hfirst : (∑ i, ((incoming i).card : ℝ) * w i) ≤ Δ * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hIn i) (hw i)
  have hout := sum_weighted_incoming_le incoming hw zero_le_one hOut
  simp only [Finset.sum_add_distrib, one_mul] at hout
  have hsecond : (∑ i, ∑ j ∈ incoming i, w j) ≤ Δ * ∑ i, w i := by
    linarith only [hout]
  calc
    _ ≤ ∑ i, ∑ j ∈ incoming i, ((C' i * C' j).trace + 3 * w i + 3 * w j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        trace_clipped_pair (hCb i) (hC' j) (hCb_le i) (hCb_cap i) (hC'_cap j)
          (hClipC i) (hClipC j)
    _ = edgeTrace incoming C' + 3 * (∑ i, ((incoming i).card : ℝ) * w i) +
        3 * (∑ i, ∑ j ∈ incoming i, w j) := by
      simp only [edgeTrace, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
    _ ≤ _ := by linarith only [hfirst, hsecond]

private theorem trace_threshold_noise_le {T κ : ℝ} (hT : 0 ≤ T) (hκ : 1 / 2 ≤ κ)
    {C Cb H B : Matrix d d ℝ} (hC : C.PosSemidef)
    (hB : B.PosSemidef) (hdom : ((2 - κ) • B - H).PosSemidef)
    (hProj : ((2 : ℝ) • Cb - T • thresholdAt T hC).PosSemidef) :
    T * (thresholdAt T hC * H).trace ≤ 3 * (Cb * B).trace := by
  have h := hdom.add (hB.smul (sub_nonneg.mpr hκ))
  have he : (2 - κ) • B - H + (κ - 1 / 2) • B = (3 / 2 : ℝ) • B - H := by
    rw [sub_add_eq_add_sub, ← add_smul]
    norm_num
  rw [he] at h
  have hp := trace_product_nonneg (thresholdAt_psd T hC) h
  have hb := trace_product_nonneg hProj hB
  simp only [mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul] at hp
  simp only [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul] at hb
  have ht := mul_nonneg hT hp
  linarith only [ht, hb]

/-- Spectral capping leaves at least half the threshold on every active
direction when the cap itself is above half the threshold. -/
theorem spectralCap_dominates_threshold {C : Matrix d d ℝ} {T q : ℝ}
    (hT : 0 ≤ T) (hq : T / 2 ≤ q) (hC : C.PosSemidef) :
    ((2 : ℝ) • spectralCap q hC - T • thresholdAt T hC).PosSemidef := by
  unfold spectralCap thresholdAt
  rw [← map_smul, ← map_smul, ← map_sub]
  have hU := isUnit_coe (U := hC.isHermitian.eigenvectorUnitary)
  apply hU.posSemidef_star_right_conjugate_iff.mpr
  rw [← diagonal_smul, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, activeAt]
  split
  · have hm := le_min (hC.eigenvalues_nonneg i) (show 0 ≤ q by linarith)
    linarith
  · have hm := le_min (le_of_not_gt ‹¬ hC.isHermitian.eigenvalues i < T / 2›) hq
    linarith

private theorem threshold_complement_psd (T : ℝ) {C : Matrix d d ℝ}
    (hC : C.PosSemidef) : (1 - thresholdAt T hC).PosSemidef := by
  obtain ⟨htr, hid⟩ := thresholdAt_projector T hC
  have he : (1 - thresholdAt T hC)ᴴ * (1 - thresholdAt T hC) =
      1 - thresholdAt T hC := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, htr,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hid, sub_self, sub_zero]
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

/-- The pre-clipping heat error is bounded by the divergence, the trace
removed in clipping and the loss of the clipped score. The constant
depends only on the maximum degree. -/
theorem draft_heat_budget (incoming : V → Finset V) {Δ t ξ T κ D : ℝ}
    (hΔ : 0 ≤ Δ)
    (hIn : ∀ i, ((incoming i).card : ℝ) ≤ Δ)
    (hOut : ∀ j, ((Finset.univ.filter fun i => j ∈ incoming i).card : ℝ) ≤ Δ)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1)
    (hT : 0 ≤ T) (hT₁ : T ≤ 1) (hκ : 1 / 2 ≤ κ) (hD : 0 ≤ D)
    {B₀ F w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {C S Cb H C' S' : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (hCb : ∀ i, (Cb i).PosSemidef)
    (hC' : ∀ i, (C' i).PosSemidef) (hS' : ∀ i, (S' i).PosSemidef)
    (hCb_le : ∀ i, (C i - Cb i).PosSemidef)
    (hCb_cap : ∀ i, (1 - Cb i).PosSemidef)
    (hC'_cap : ∀ i, (1 - C' i).PosSemidef) (hS'_cap : ∀ i, (1 - S' i).PosSemidef)
    (hProj : ∀ i, ((2 : ℝ) • Cb i - T • thresholdAt T (hC i)).PosSemidef)
    (hNoise : ∀ i, ((2 - κ) • (S i + incomingCovariance incoming ξ C i) - H i).PosSemidef)
    (hClipC : ∀ i, TraceBound (C i - C' i) (3 * w i))
    (hClipS : ∀ i, TraceBound (S i - S' i) (3 * w i))
    (hDormant : ∀ i, ((1 - thresholdAt T (hC i)) * C i).trace ≤
      ((1 - thresholdAt T (hC' i)) * C' i).trace + w i)
    (hB₀ : (∑ i, B₀ i) ≤ (1 + Δ) * (D + ∑ i, w i))
    (hF : ∀ i, F i = B₀ i + t * T *
      (((1 - thresholdAt T (hC i)) * C i).trace + (thresholdAt T (hC i) * H i).trace)) :
    let P := fun i => thresholdAt T (hC' i)
    (∑ i, F i) ≤ (20 + 20 * Δ) *
      (D + (∑ i, w i) + t * (draftDormant T C' S' P + ξ * edgeTrace incoming C')) := by
  intro P
  let W := ∑ i, w i
  let Q := ∑ i, ((1 - P i) * C' i).trace
  let R := ∑ i, (C' i * S' i).trace
  let L := draftDormant T C' S' P + ξ * edgeTrace incoming C'
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ =>
    trace_product_nonneg (threshold_complement_psd T (hC' i)) (hC' i)
  have hL : 0 ≤ L := add_nonneg (draftDormant_nonneg hT hC' hS')
    (mul_nonneg hξ (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => trace_product_nonneg (hC' i) (hC' j)))
  have hL' : T * Q + R + ξ * edgeTrace incoming C' ≤ L := by
    have hpos : 0 ≤ ∑ i, (P i * S' i).trace := Finset.sum_nonneg fun i _ =>
      trace_product_nonneg (thresholdAt_psd T (hC' i)) (hS' i)
    dsimp only [L, draftDormant, Q, R]
    simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    linarith only [mul_nonneg hT hpos]
  have hDormant' : (∑ i, ((1 - thresholdAt T (hC i)) * C i).trace) ≤ Q + W := by
    rw [show Q + W = ∑ i, (((1 - P i) * C' i).trace + w i) from
      (Finset.sum_add_distrib).symm]
    exact Finset.sum_le_sum fun i _ => hDormant i
  have hwithin : (∑ i, (Cb i * S i).trace) ≤ R + 6 * W := by
    calc
      _ ≤ ∑ i, ((C' i * S' i).trace + 6 * w i) := by
        apply Finset.sum_le_sum
        intro i _
        have h := trace_clipped_pair (hCb i) (hS' i) (hCb_le i) (hCb_cap i) (hS'_cap i)
          (hClipC i) (hClipS i)
        linarith only [h]
      _ = _ := by simp only [R, W, Finset.sum_add_distrib, Finset.mul_sum]
  have hEdges := sum_clipped_edges incoming hIn hOut hw hCb hC' hCb_le hCb_cap hC'_cap hClipC
  have hNoise' : (∑ i, T * (thresholdAt T (hC i) * H i).trace) ≤
      3 * (R + ξ * edgeTrace incoming C' + (6 + 6 * Δ) * W) := by
    have hLocal (i : V) :
        T * (thresholdAt T (hC i) * H i).trace ≤
          3 * ((Cb i * S i).trace + ξ * ∑ j ∈ incoming i, (Cb i * C j).trace) := by
      have h := trace_threshold_noise_le hT hκ (hC i)
        ((hS i).add (incomingCovariance_posSemidef incoming hξ hC i)) (hNoise i) (hProj i)
      simpa only [mul_add, trace_add, incomingCovariance, Matrix.mul_smul, trace_smul,
        smul_eq_mul, Matrix.mul_sum, trace_sum] using h
    have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLocal i)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
    have hEdges' := mul_le_mul_of_nonneg_left hEdges hξ
    have hErr := mul_le_mul_of_nonneg_right hξ₁
      (show 0 ≤ (6 * Δ) * W by positivity)
    rw [← Finset.mul_sum]
    linarith only [hSum, hwithin, hEdges', hErr]
  have hSource : (∑ i, F i) =
      (∑ i, B₀ i) + t * (T * (∑ i, ((1 - thresholdAt T (hC i)) * C i).trace) +
        ∑ i, T * (thresholdAt T (hC i) * H i).trace) := by
    simp only [hF, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_assoc]
  have hLeakage : T * (∑ i, ((1 - thresholdAt T (hC i)) * C i).trace) +
      (∑ i, T * (thresholdAt T (hC i) * H i).trace) ≤
        3 * L + (19 + 18 * Δ) * W := by
    have hdrop := mul_le_mul_of_nonneg_right hT₁ hW
    have hkeep := mul_le_mul_of_nonneg_left hDormant' hT
    linarith only [hkeep, hdrop, hNoise', hL', mul_nonneg hT hQ]
  have hErr := mul_le_mul_of_nonneg_right ht₁
    (show 0 ≤ (19 + 18 * Δ) * W by positivity)
  have hTotal := mul_le_mul_of_nonneg_left hLeakage ht
  change (∑ i, F i) ≤ (20 + 20 * Δ) * (D + W + t * L)
  rw [hSource]
  linarith only [hB₀, hErr, hTotal, hD, hW, mul_nonneg hΔ hD, mul_nonneg hΔ hW,
    mul_nonneg ht hL, mul_nonneg hΔ (mul_nonneg ht hL)]

end Networks.Lupin

namespace Networks.Heat

open Matrix Lupin HeatClip
open scoped BigOperators MatrixOrder

variable {V d : Type} [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d]

/-- The old heat error for the jointly clipped covariances. The interference
input is the upper covariance comparison for the original senders. -/
theorem covariance_clipping_budget (incoming : V → Finset V) (Δ : ℝ)
    {t ξ T κ D : ℝ} (hΔ : 0 ≤ Δ)
    (hIn : ∀ i, ((incoming i).card : ℝ) ≤ Δ)
    (hOut : ∀ j, ((Finset.univ.filter fun i => j ∈ incoming i).card : ℝ) ≤ Δ)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1)
    (hT : 0 ≤ T) (hT₁ : T ≤ 1 / 100) (hκ : 1 / 2 ≤ κ) (hD : 0 ≤ D)
    {B₀ F : V → ℝ} {C S H : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (hNoise : ∀ i, ((2 - κ) • (S i + incomingCovariance incoming ξ C i) - H i).PosSemidef)
    (hB₀ :
      let w := fun i => spectralExcess (1 / 10) ((hC i).add (hS i))
      (∑ i, B₀ i) ≤ (1 + Δ) * (D + ∑ i, w i))
    (hF : ∀ i, F i = B₀ i + t * T *
      (((1 - thresholdAt T (hC i)) * C i).trace + (thresholdAt T (hC i) * H i).trace)) :
    let C' := fun i => clipCov (1 / 10) ((hC i).add (hS i)) (C i)
    let S' := fun i => clipCov (1 / 10) ((hC i).add (hS i)) (S i)
    let w := fun i => spectralExcess (1 / 10) ((hC i).add (hS i))
    let P := fun i => thresholdAt T (clipCov_posSemidef (1 / 10) ((hC i).add (hS i)) (hC i))
    (∑ i, F i) ≤ (20 + 20 * Δ) *
      (D + (∑ i, w i) + t * (draftDormant T C' S' P + ξ * edgeTrace incoming C')) := by
  intro C' S' w P
  let q : ℝ := 1 / 10
  let hTotal (i : V) := (hC i).add (hS i)
  let Cb := fun i => Heat.spectralCap q (hC i)
  have hq : 0 < q := by norm_num [q]
  have hw (i : V) : 0 ≤ w i := spectralExcess_nonneg q (hTotal i)
  have hC' (i : V) : (C' i).PosSemidef := clipCov_posSemidef q (hTotal i) (hC i)
  have hS' (i : V) : (S' i).PosSemidef := clipCov_posSemidef q (hTotal i) (hS i)
  have hCb (i : V) : (Cb i).PosSemidef := spectralCap_posSemidef hq.le (hC i)
  have hCb_le (i : V) : (C i - Cb i).PosSemidef := spectralCap_le q (hC i)
  have hC_le (i : V) : (C i + S i - C i).PosSemidef := by simpa using hS i
  have hS_le (i : V) : (C i + S i - S i).PosSemidef := by simpa using hC i
  have cap_one {A : Matrix d d ℝ} (h : (q • 1 - A).PosSemidef) : (1 - A).PosSemidef := by
    have hqOne : 0 ≤ 1 - q := by norm_num [q]
    convert h.add (PosSemidef.one.smul hqOne) using 1
    module
  have hCb_cap (i : V) : (1 - Cb i).PosSemidef :=
    cap_one (spectralCap_le_identity q (hC i))
  have hC'_cap (i : V) : (1 - C' i).PosSemidef :=
    cap_one (clipCov_le_identity hq.le (hTotal i) (hC_le i))
  have hS'_cap (i : V) : (1 - S' i).PosSemidef :=
    cap_one (clipCov_le_identity hq.le (hTotal i) (hS_le i))
  have hProj (i : V) : ((2 : ℝ) • Cb i - T • thresholdAt T (hC i)).PosSemidef := by
    exact spectralCap_dominates_threshold hT (by dsimp only [q]; linarith only [hT₁]) (hC i)
  have hClipC (i : V) : TraceBound (C i - C' i) (3 * w i) :=
    clipCov_traceDecomposition hq (hTotal i) (hC i) (hC_le i)
  have hClipS (i : V) : TraceBound (S i - S' i) (3 * w i) :=
    clipCov_traceDecomposition hq (hTotal i) (hS i) (hS_le i)
  have hDormant (i : V) :
      ((1 - thresholdAt T (hC i)) * C i).trace ≤ ((1 - P i) * C' i).trace + w i := by
    have hd := threshold_dormancy T (hC i) (clipZ_posSemidef q (hTotal i))
      (clipZ_le_one hq.le (hTotal i)) (hC' i)
    have hs : (S' i).trace ≤ (S i).trace := clipCov_trace_le hq.le (hTotal i) (hS i)
    have hw' : (C i).trace - (C' i).trace + ((S i).trace - (S' i).trace) = w i :=
      clipCov_pair_excess hq.le (hC i) (hS i)
    change ((1 - thresholdAt T (hC i)) * C i).trace ≤
      ((1 - P i) * C' i).trace + ((C i).trace - (C' i).trace) at hd
    linarith only [hd, hs, hw']
  exact draft_heat_budget incoming hΔ hIn hOut ht ht₁ hξ hξ₁ hT
    (by linarith only [hT₁]) hκ hD hw hC hS hCb hC' hS' hCb_le hCb_cap hC'_cap hS'_cap
    hProj hNoise hClipC hClipS hDormant hB₀ hF

end Networks.Heat
