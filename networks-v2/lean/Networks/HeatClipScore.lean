import Networks.HeatClipCore
import Networks.HeatClipLogDet
import Mathlib.Tactic.Module

/-! Score comparison for one clipped pair and its receiver noise. -/

noncomputable section

namespace Networks.HeatClip

open Matrix Lupin
open scoped MatrixOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem noise_score_change {r α β a : ℝ} (hr : 0 < r) (hr₂ : r⁻¹ ≤ 2)
    {C S X Y : Matrix d d ℝ} (hC : C.PosSemidef) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h : TraceBound (X - Y) a) :
    gaussianScore r α β C S X ≤ gaussianScore r α β C S Y + 2 * a := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := h
  have hu := gaussianScore_noise_move (α := α) (β := β) (S := S) hr hC hX hY hA hB he
  have h₁ := mul_le_mul_of_nonneg_right hr₂ (add_nonneg hA.trace_nonneg hB.trace_nonneg)
  have h₂ := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [(abs_le.mp hu).2, h₁, h₂]

/-- The score gain and interference-change cost at one vertex. The noise
arguments in `gaussianScore` include the physical factor `t`. -/
theorem gaussianScore_clipping_local {r t Q κ c z T w W : ℝ}
    {C S C' S' H Hb H₀ H₁ : Matrix d d ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 100) (hr₀ : 1 - t ≤ r) (hr₁ : r ≤ 1)
    (hQ : Q ≤ 1) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1 / 100)
    (hc : |c / r - T| ≤ t ^ 2 * T) (hz : |z - T| ≤ t ^ 2 * T)
    (hC : C.PosSemidef) (hS : S.PosSemidef) (hC' : C'.PosSemidef)
    (hH : H.PosSemidef) (hHb : Hb.PosSemidef) (hH₀ : H₀.PosSemidef) (hH₁ : H₁.PosSemidef)
    (hHbcap : (Q • 1 - Hb).PosSemidef) (hHcap : (H - Hb).PosSemidef)
    (hHcomp : (H - κ • H₀).PosSemidef)
    (hcap : C' + S' = spectralCap (1 / 10) (hC.add hS))
    (hw : w = (C + S - spectralCap (1 / 10) (hC.add hS)).trace)
    (hw₀ : 0 ≤ w) (hW₀ : 0 ≤ W)
    (hCsplit : TraceBound (C - C') (3 * w)) (hSsplit : TraceBound (S - S') (3 * w))
    (hHsplit : TraceBound (H₀ - H₁) (3 * W))
    (htail : (H - Hb).trace ≤ (2 - κ) * W) :
    gaussianScore r (1 / (r + c)) (1 / (1 + z)) C S (t • Hb) ≤
      gaussianScore r (1 / (r + c)) (1 / (1 + z)) C' S' ((κ * t) • H₁) -
        (1 / 16) * w + 42 * t * w + 10 * t * W := by
  let α := (r + c)⁻¹
  let β := (1 + z)⁻¹
  let R : Matrix d d ℝ := r • 1 + t • Hb
  have hr₂ : 1 / 2 ≤ r := by linarith only [hr₀, ht₁]
  have hr : 0 < r := by linarith only [hr₂]
  have hrinv : r⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hr₂
  have hR₀ : (1 - t) • (1 : Matrix d d ℝ) ≤ R := by
    rw [Matrix.le_iff]
    convert ((Matrix.PosSemidef.one (n := d) (R := ℝ)).smul (sub_nonneg.mpr hr₀)).add
      (hHb.smul ht) using 1
    dsimp [R]
    module
  have hR₁ : R ≤ (1 + t) • (1 : Matrix d d ℝ) := by
    rw [Matrix.le_iff]
    have hQ' : 0 ≤ 1 + t - r - t * Q := by
      linarith only [hr₁, mul_le_mul_of_nonneg_left hQ ht]
    convert ((Matrix.PosSemidef.one (n := d) (R := ℝ)).smul hQ').add (hHbcap.smul ht) using 1
    dsimp [R]
    module
  have hres : (Real.log (r • 1 + C + t • Hb).det - Real.log (1 + C).det) -
      (Real.log (r • 1 + C' + t • Hb).det - Real.log (1 + C').det) ≤ 6 * t * w := by
    obtain ⟨A, B, hA, hB, he, hab⟩ := hCsplit
    have ht' : 0 < 1 - t := by linarith only [ht₁]
    have hm := residual_move ht (by linarith only [ht₁]) hR₀ hR₁ hC hC' hA hB he
    have hδ : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ ht']
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - t) by linarith only [ht₁]) ht
      linarith only [hh]
    have h₁ := mul_le_mul_of_nonneg_left hab (div_nonneg ht ht'.le)
    have h₂ := mul_le_mul_of_nonneg_right hδ (show 0 ≤ 3 * w by positivity)
    have hlog {X : Matrix d d ℝ} : X + R = r • 1 + X + t • Hb := by
      dsimp [R]
      abel
    rw [hlog, hlog] at hm
    linarith only [(abs_le.mp hm).2, h₁, h₂]
  obtain ⟨hα, hβ⟩ := prices_close ht ht₁ hr₀ hr₁ hT₀ hT₁ hc hz
  have hfixed := gaussianScore_fixed_noise ht hT₀ hT₁ (hC.add hS) hcap hw hw₀
    hα hβ hCsplit hSsplit hres
  have htail' : TraceBound (t • Hb - t • H) (2 * t * W) := by
    refine ⟨0, t • (H - Hb), PosSemidef.zero, hHcap.smul ht, ?_, ?_⟩
    · module
    · simp only [Matrix.trace_zero, zero_add, Matrix.trace_smul, smul_eq_mul]
      have h₁ := mul_le_mul_of_nonneg_right (show 2 - κ ≤ 2 by linarith only [hκ₀]) hW₀
      have h₂ := mul_le_mul_of_nonneg_left (htail.trans h₁) ht
      linarith only [h₂]
  have hfirst := noise_score_change (α := α) (β := β) (S := S') hr hrinv hC'
    (hHb.smul ht) (hH.smul ht) htail'
  have hle : (κ * t) • H₀ ≤ t • H := by
    rw [Matrix.le_iff]
    simpa only [smul_sub, smul_smul, mul_comm t κ] using hHcomp.smul ht
  have hmid := gaussianScore_noise_antitone (α := α) (β := β) (S := S') hr hC'
    (hH₀.smul (mul_nonneg hκ₀ ht)) hle
  have hlast' : TraceBound ((κ * t) • H₀ - (κ * t) • H₁) (3 * t * W) := by
    rw [← smul_sub]
    apply (hHsplit.smul (mul_nonneg hκ₀ ht)).weaken
    have hh := mul_le_mul_of_nonneg_right hκ₁ (show 0 ≤ t * W by positivity)
    linarith only [hh]
  have hlast := noise_score_change (α := α) (β := β) (S := S') hr hrinv hC'
    (hH₀.smul (mul_nonneg hκ₀ ht)) (hH₁.smul (mul_nonneg hκ₀ ht)) hlast'
  simp only [one_div]
  change gaussianScore r α β C S (t • Hb) ≤ _
  linarith only [hfixed, hfirst, hmid, hlast]

end Networks.HeatClip
