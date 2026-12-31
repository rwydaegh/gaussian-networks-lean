import Capacity.LogDet
import Capacity.Reduction
import Mathlib.Analysis.Matrix.Order

/-! The quantitative first-order expansion for complementary Gaussian inputs. -/
noncomputable section

namespace Capacity.GaussianLower

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator


variable {n : ℕ}

private theorem complement_idem {P : Sq n} (hp : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hp, sub_self, sub_zero]

private theorem projection_psd {P : Sq n} (hP : Pᵀ = P) (hp : P * P = P) :
    P.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hP, hp] using
    posSemidef_conjTranspose_mul_self P

private theorem projection_norm {P : Sq n} (hP : Pᵀ = P) (hp : P * P = P) :
    ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hp] at h
  nlinarith [norm_nonneg P]

private theorem one_add_projection_mul {P : Sq n} (hp : P * P = P) :
    (1 + P) * (1 - (1 / 2 : ℝ) • P) = 1 := by
  simp only [mul_sub, mul_smul_comm, add_mul, one_mul, mul_one, hp, smul_add]
  module

private theorem one_add_projection_inv {P : Sq n} (hp : P * P = P) :
    (1 + P)⁻¹ = 1 - (1 / 2 : ℝ) • P := by
  exact inv_eq_right_inv (one_add_projection_mul hp)

private theorem trace_DQD {P D : Sq n} (hP : Pᵀ = P) (hp : P * P = P)
    (hD : Dᵀ = D) :
    (P * (D * (1 - P) * D)).trace = Tangent.frobSq (P * D * (1 - P)) := by
  let Q : Sq n := 1 - P
  have hQ : Qᵀ = Q := by simp [Q, hP]
  have hq : Q * Q = Q := complement_idem hp
  change _ = Tangent.frobSq (P * D * Q)
  rw [Tangent.frobSq, transpose_mul, transpose_mul, hP, hQ, hD]
  simp only [mul_assoc, ← mul_assoc P P, hp]
  have hh : D * (P * (D * Q)) * Q = D * (P * (D * Q)) := by
    rw [mul_assoc D, mul_assoc P, mul_assoc D Q Q, hq]
  rw [trace_mul_comm Q, hh, trace_mul_comm D]
  simp only [← mul_assoc, Q]

private theorem trace_norm_bound (M : Sq n) : |M.trace| ≤ (n : ℝ) * ‖M‖ := by
  simpa only [one_mul, mul_one, transpose_one, Tangent.frobSq, trace_one,
    Fintype.card_fin, mul_comm] using Tangent.quadratic_trace M (1 : Sq n)


private theorem scaled_transfer (a : ℝ) (M S : Sq n) :
    (a • M) * S * (a • M)ᵀ = a ^ 2 • (M * S * Mᵀ) := by
  rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, pow_two]

private theorem second_transfer (t : ℝ) (F Q : Sq n) :
    (1 - (t / 2) • F) * Q * (1 - (t / 2) • F) =
      Q - (t / 2) • (F * Q + Q * F) + (t ^ 2 / 4) • (F * Q * F) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add, smul_sub]
  rw [show t / 2 * (t / 2) = t ^ 2 / 4 by ring]
  abel

private theorem contraction_transfer {M Q : Sq n} (hq : ‖Q‖ ≤ 1) :
    ‖M * Q * M‖ ≤ ‖M‖ ^ 2 := by
  refine (norm_mul_le _ _).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg M) hq)) (norm_nonneg M)

private theorem norm_smul_nonneg (a : ℝ) (ha : 0 ≤ a) (X : Sq n) :
    ‖a • X‖ = a * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

/-- First-order and quadratic parts of the interference at the second receiver. -/
private theorem receiver_terms {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10)
    {P F : Sq n} (hP : Pᵀ = P) (hp : P * P = P) (hF : ‖F‖ ≤ 1) :
    let Q := 1 - P
    let B := ((1 - 3 * t / 4) ^ 2 - 1) • P
    let C := (t / 2) • (F * Q + Q * F)
    let E := (t ^ 2 / 4) • (F * Q * F)
    ‖B‖ ≤ 2 * t ∧ ‖B - C + E‖ ≤ 3 * t ∧ |E.trace| ≤ (n : ℝ) * (t ^ 2 / 4) := by
  let Q : Sq n := 1 - P
  let b := (1 - 3 * t / 4) ^ 2 - 1
  let B := b • P
  let C := (t / 2) • (F * Q + Q * F)
  let E := (t ^ 2 / 4) • (F * Q * F)
  have ht2 : t ^ 2 ≤ t / 10 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hq : ‖Q‖ ≤ 1 := projection_norm (by simp [Q, hP]) (complement_idem hp)
  have hb : ‖B‖ ≤ 3 * t / 2 := by
    have h : b ≤ 0 := by dsimp [b]; nlinarith
    unfold B
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos h]
    refine (mul_le_of_le_one_right (neg_nonneg.mpr h) (projection_norm hP hp)).trans ?_
    dsimp [b]
    nlinarith [sq_nonneg t]
  have hc : ‖C‖ ≤ t := by
    unfold C
    rw [norm_smul_nonneg _ (by positivity)]
    calc
      t / 2 * ‖F * Q + Q * F‖ ≤ t / 2 * (‖F‖ * ‖Q‖ + ‖Q‖ * ‖F‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (by positivity)
      _ ≤ t / 2 * (1 * 1 + 1 * 1) := by gcongr
      _ = t := by ring
  have he : ‖E‖ ≤ t ^ 2 / 4 := by
    unfold E
    rw [norm_smul_nonneg _ (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    exact (contraction_transfer hq).trans (by nlinarith [norm_nonneg F])
  change ‖B‖ ≤ 2 * t ∧ ‖B - C + E‖ ≤ 3 * t ∧ |E.trace| ≤ _
  refine ⟨by linarith, ?_, (trace_norm_bound E).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n))⟩
  have h := (norm_add_le (B - C) E).trans
    (add_le_add ((norm_sub_le B C).trans (add_le_add hb hc)) he)
  linarith


private abbrev logarithm (M : Sq n) : ℝ := Real.log M.det

def logDifference (P D F : Sq n) (t : ℝ) : ℝ :=
  let Q := 1 - P
  let c := 1 - 3 * t / 4
  let K := 1 - (t / 2) • F
  logarithm (1 + P + t • (D * Q * D)) - logarithm (1 + t • (D * Q * D)) +
    (logarithm (1 + c ^ 2 • P + K * Q * K) - logarithm (1 + c ^ 2 • P))

private theorem channel_logDifference {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (s ξ : ℚ) (A B R : Matrix (Fin d) (Fin d) ℚ) (P : Sq (d * k))
    (hP : Pᵀ = P) (hp : P * P = P) :
    let H := Physical.channel s ξ A B R
    let D : Sq (d * k) := 1 + (ξ : ℝ) • (show Sq (d * k) from H.lift k A)
    let F : Sq (d * k) := (ξ : ℝ) ^ 2 •
      ((s : ℝ) • (show Sq (d * k) from H.lift k B) + (s : ℝ) ^ 2 •
        (show Sq (d * k) from H.lift k R))
    Dᵀ = D → Fᵀ = F →
      2 * ((d * k : ℕ) : ℝ) * H.gaussianRate k P (show Sq (d * k) from 1 - P) =
        logDifference P D F ((s : ℝ) ^ 12) := by
  let H := Physical.channel s ξ A B R
  let D : Sq (d * k) := 1 + (ξ : ℝ) • (show Sq (d * k) from H.lift k A)
  let F : Sq (d * k) := (ξ : ℝ) ^ 2 •
      ((s : ℝ) • (show Sq (d * k) from H.lift k B) + (s : ℝ) ^ 2 •
        (show Sq (d * k) from H.lift k R))
  let t := (s : ℝ) ^ 12
  let Q : Sq (d * k) := 1 - P
  let c := 1 - 3 * t / 4
  let K : Sq (d * k) := 1 - (t / 2) • F
  change Dᵀ = D → Fᵀ = F →
    2 * ((d * k : ℕ) : ℝ) * H.gaussianRate k P Q = logDifference P D F t
  intro hD hF
  have hK : Kᵀ = K := by simp [K, hF]
  have h₁ := projection_psd hP hp
  have h₂ : Q.PosSemidef := projection_psd (by simp [Q, hP]) (complement_idem hp)
  obtain ⟨hl₁, hl₂, hl₃, hl₄⟩ := Physical.links s ξ A B R k
  change H.lift k H.h11 = 1 at hl₁
  change H.lift k H.h12 = (s : ℝ) ^ 6 • D at hl₂
  change H.lift k H.h21 = c • (1 : Sq (d * k)) at hl₃
  change H.lift k H.h22 = K at hl₄
  have hT₁ : H.transfer k H.h11 P = P := by
    change H.lift k H.h11 * P * (H.lift k H.h11)ᵀ = P
    rw [hl₁, transpose_one, one_mul, mul_one]
  have hT₂ : H.transfer k H.h12 Q = t • (D * Q * D) := by
    change H.lift k H.h12 * Q * (H.lift k H.h12)ᵀ = _
    rw [hl₂, scaled_transfer, hD]
    congr 1
    dsimp [t]
    ring
  have hT₃ : H.transfer k H.h21 P = c ^ 2 • P := by
    change H.lift k H.h21 * P * (H.lift k H.h21)ᵀ = _
    rw [hl₃, scaled_transfer, transpose_one, one_mul, mul_one]
  have hT₄ : H.transfer k H.h22 Q = K * Q * K := by
    change H.lift k H.h22 * Q * (H.lift k H.h22)ᵀ = _
    rw [hl₄, hK]
  have hx : 0 < (1 + H.transfer k H.h11 P + H.transfer k H.h12 Q).det := by
    rw [add_assoc]
    exact one_pos.trans_le (Channel.det_noise_ge_one
      ((H.transfer_psd H.h11 h₁).add (H.transfer_psd H.h12 h₂)))
  have hy : 0 < (1 + H.transfer k H.h21 P + H.transfer k H.h22 Q).det := by
    rw [add_assoc]
    exact one_pos.trans_le (Channel.det_noise_ge_one
      ((H.transfer_psd H.h21 h₁).add (H.transfer_psd H.h22 h₂)))
  obtain ⟨hz, hw⟩ := H.interference_det_pos h₁ h₂
  rw [Nat.cast_mul]
  have hmul : 2 * (d : ℝ) * (k : ℝ) = 2 * ((d : ℝ) * (k : ℝ)) := mul_assoc _ _ _
  unfold Channel.gaussianRate
  change (2 * ((d : ℝ) * (k : ℝ))) * (_ / (2 * (d : ℝ) * (k : ℝ))) = _
  rw [← hmul, mul_div_cancel₀ _ (H.normalization_pos hd hk).ne']
  unfold Channel.detRatio
  rw [Real.log_div (mul_pos hx hy).ne' (mul_pos hz hw).ne',
    Real.log_mul hx.ne' hy.ne', Real.log_mul hz.ne' hw.ne',
    hT₁, hT₂, hT₃, hT₄]
  unfold logDifference logarithm
  dsimp only
  ring

/-- Uniform error in twice the complementary Gaussian sum information. -/
theorem expansion (P D F : Sq n) (hP : Pᵀ = P) (hp : P * P = P)
    (hD : Dᵀ = D) (hF : Fᵀ = F) (hDn : ‖D‖ ≤ 11 / 10) (hFn : ‖F‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 10) :
    |logDifference P D F t - (n : ℝ) * Real.log 2 -
      (t / 2) * ((F * (P - 1)).trace - Tangent.frobSq (P * D * (1 - P)))| ≤
      44 * (n : ℝ) * t ^ 2 := by
  let Q : Sq n := 1 - P
  let A := t • (D * Q * D)
  let c := 1 - 3 * t / 4
  let B := (c ^ 2 - 1) • P
  let C := (t / 2) • (F * Q + Q * F)
  let E := (t ^ 2 / 4) • (F * Q * F)
  let J := B - C + E
  let I : Sq n := 1
  let U := (2 : ℝ) • I
  have hQ : Qᵀ = Q := by simp [Q, hP]
  have hIn : ‖A‖ ≤ 2 * t := by
    unfold A
    rw [norm_smul_nonneg _ ht, mul_comm 2 t]
    exact mul_le_mul_of_nonneg_left
      ((contraction_transfer (projection_norm hQ (complement_idem hp))).trans
        (show ‖D‖ ^ 2 ≤ 2 by nlinarith [norm_nonneg D])) ht
  obtain ⟨hBn, hJn, hEt⟩ := receiver_terms ht ht' hP hp hFn
  change ‖B‖ ≤ 2 * t at hBn
  change ‖J‖ ≤ 3 * t at hJn
  change |E.trace| ≤ (n : ℝ) * (t ^ 2 / 4) at hEt
  have hAh : A.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    change Aᵀ = A
    simp only [A, transpose_smul, transpose_mul, hD, hQ, mul_assoc]
  have hBh : B.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    change Bᵀ = B
    simp only [B, transpose_smul, hP]
  have hJh : J.IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    change Jᵀ = J
    simp only [J, B, C, E, transpose_smul, transpose_mul, transpose_sub, transpose_add,
      hP, hF, hQ, add_comm, mul_assoc]
  have hIP : I ≤ I + P := by
    rw [Matrix.le_iff, add_comm I P, add_sub_cancel_right]
    exact projection_psd hP hp
  have hIU : I ≤ U := by
    rw [Matrix.le_iff, show U - I = I by unfold U; module]
    exact PosSemidef.one
  have errorBound (M : Sq n) (a : ℝ) (ha : 0 ≤ a) (hm : ‖M‖ ≤ a * t) :
      2 * (n : ℝ) * ‖M‖ ^ 2 ≤ 2 * a ^ 2 * (n : ℝ) * t ^ 2 := by
    calc
      _ ≤ 2 * (n : ℝ) * (a * t) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg M) hm 2) (by positivity)
      _ = _ := by ring
  have e₁ := (LogDet.log_det_expansion hIP hAh (by linarith)).trans
    (by simpa only [Fintype.card_fin] using errorBound A 2 (by norm_num) hIn)
  have e₂ := (LogDet.log_det_expansion (le_refl I) hAh (by linarith)).trans
    (by simpa only [Fintype.card_fin] using errorBound A 2 (by norm_num) hIn)
  have e₃ := (LogDet.log_det_expansion hIU hJh (by linarith)).trans
    (by simpa only [Fintype.card_fin] using errorBound J 3 (by norm_num) hJn)
  have e₄ := (LogDet.log_det_expansion hIP hBh (by linarith)).trans
    (by simpa only [Fintype.card_fin] using errorBound B 2 (by norm_num) hBn)
  have hUinv : U⁻¹ = (1 / 2 : ℝ) • I := by
    apply inv_eq_right_inv
    simp only [U, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num [I]
  have hUlog : Real.log U.det = (n : ℝ) * Real.log 2 := by
    simp only [U, I, det_smul, det_one, mul_one, Fintype.card_fin, Real.log_pow]
  have hIlog : Real.log I.det = 0 := by simp [I]
  have hIinv : I⁻¹ = I := inv_one
  have hsum : I + c ^ 2 • P + (I - (t / 2) • F) * Q * (I - (t / 2) • F) = U + J := by
    unfold I
    rw [second_transfer]
    dsimp only [U, I, J, B, Q, C, E]
    module
  have hsub : I + c ^ 2 • P = I + P + B := by unfold B; module
  have eA : ((I + P)⁻¹ * A).trace - (I⁻¹ * A).trace =
      -(t / 2) * Tangent.frobSq (P * D * Q) := by
    rw [hIinv, one_add_projection_inv hp]
    simp only [I, A, sub_mul, smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul,
      one_mul, smul_eq_mul]
    rw [show (P * (D * Q * D)).trace = Tangent.frobSq (P * D * Q) from trace_DQD hP hp hD]
    ring
  have eB : ((I + P)⁻¹ * B).trace = B.trace / 2 := by
    rw [one_add_projection_inv hp]
    simp only [B, sub_mul, smul_mul_assoc, mul_smul_comm, hp, trace_sub, trace_smul,
      one_mul, smul_eq_mul]
    ring
  have eC : C.trace = t * (F * Q).trace := by
    simp only [C, trace_smul, trace_add, trace_mul_comm Q F, smul_eq_mul]
    ring
  have eJ : (U⁻¹ * J).trace - ((I + P)⁻¹ * B).trace =
      -(t / 2) * (F * Q).trace + E.trace / 2 := by
    rw [hUinv, eB]
    simp only [I, J, smul_mul_assoc, one_mul, trace_smul, trace_add, trace_sub, eC,
      smul_eq_mul]
    ring
  have eF : (F * (P - 1)).trace = -(F * Q).trace := by
    rw [show P - 1 = -Q by simp [Q]]
    simp
  rw [eF]
  unfold logDifference
  change |logarithm (I + P + A) - logarithm (I + A) +
    (logarithm (I + c ^ 2 • P + (I - (t / 2) • F) * Q * (I - (t / 2) • F)) -
      logarithm (I + c ^ 2 • P)) - _ - _| ≤ _
  rw [hsum, hsub]
  unfold logarithm
  obtain ⟨e₁l, e₁u⟩ := abs_le.mp e₁
  obtain ⟨e₂l, e₂u⟩ := abs_le.mp e₂
  obtain ⟨e₃l, e₃u⟩ := abs_le.mp e₃
  obtain ⟨e₄l, e₄u⟩ := abs_le.mp e₄
  obtain ⟨eEl, eEu⟩ := abs_le.mp hEt
  rw [hIlog] at e₂l e₂u
  rw [hUlog] at e₃l e₃u
  have herr : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [e₁l, e₁u, e₂l, e₂u, e₃l, e₃u, e₄l, e₄u, eEl, eEu,
    eA, eJ, herr]

/-- The Gaussian half of the entropy estimate used by the reduction. -/
theorem entropy_lower {l : ℕ} (hl : 0 < l) (g : Data l) (s ξ : ℚ)
    (hs : 0 ≤ s) (hs' : s ≤ 1 / 10)
    (hD : ∀ k : ℕ, let D := g.lift k (1 + ξ • g.A); Dᵀ = D ∧ ‖D‖ ≤ 11 / 10)
    (hF : ∀ k : ℕ, let F := g.lift k (ξ ^ 2 • (s • g.B + s ^ 2 • g.R));
      Fᵀ = F ∧ ‖F‖ ≤ 1) :
    ∀ k : ℕ, 0 < k → ∀ P, Projection P →
      ((l * g.m * k : ℕ) : ℝ) * (Real.log 2 / 2 - 22 * (s : ℝ) ^ 15) +
        (s : ℝ) ^ 12 / 4 * g.coeff s ξ k P ≤
        ((l * g.m * k : ℕ) : ℝ) * (g.H s ξ).gaussianRate k P ((1 : Sq (l * g.m * k)) - P) := by
  intro k hk P hp
  let H := g.H s ξ
  let D := g.lift k (1 + ξ • g.A)
  let F := g.lift k (ξ ^ 2 • (s • g.B + s ^ 2 • g.R))
  let t := (s : ℝ) ^ 12
  have hd : 0 < l * g.m := Nat.mul_pos hl g.positive
  have hs₀ : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hs₁ : (s : ℝ) ≤ 1 / 10 := by
    have hh : (s : ℝ) ≤ (((1 / 10 : ℚ)) : ℝ) := by exact_mod_cast hs'
    norm_num at hh ⊢
    exact hh
  have ht : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 / 10 :=
    (pow_le_of_le_one hs₀ (hs₁.trans (by norm_num)) (by decide : 12 ≠ 0)).trans hs₁
  have hD' : D = 1 + (ξ : ℝ) • g.lift k g.A := by
    unfold D Data.lift
    rw [Channel.lift_add, Channel.lift_one, Channel.lift_smul]
  have hF' : F = (ξ : ℝ) ^ 2 • ((s : ℝ) • g.lift k g.B + (s : ℝ) ^ 2 • g.lift k g.R) := by
    unfold F Data.lift
    rw [Channel.lift_smul, Channel.lift_add, Channel.lift_smul, Channel.lift_smul, Rat.cast_pow,
      Rat.cast_pow]
  obtain ⟨hDt, hDn⟩ := hD k
  obtain ⟨hFt, hFn⟩ := hF k
  change Dᵀ = D at hDt
  change Fᵀ = F at hFt
  have he := (abs_le.mp (expansion P D F hp.1 hp.2 hDt hFt hDn hFn ht ht₁)).1
  have h := channel_logDifference hd hk s ξ g.A g.B g.R P hp.1 hp.2
  dsimp only at h
  change (1 + (ξ : ℝ) • g.lift k g.A)ᵀ = 1 + (ξ : ℝ) • g.lift k g.A →
    ((ξ : ℝ) ^ 2 • ((s : ℝ) • g.lift k g.B + (s : ℝ) ^ 2 • g.lift k g.R))ᵀ =
      (ξ : ℝ) ^ 2 • ((s : ℝ) • g.lift k g.B + (s : ℝ) ^ 2 • g.lift k g.R) →
      2 * ((l * g.m * k : ℕ) : ℝ) * H.gaussianRate k P ((1 : Sq (l * g.m * k)) - P) =
        logDifference P (1 + (ξ : ℝ) • g.lift k g.A)
          ((ξ : ℝ) ^ 2 • ((s : ℝ) • g.lift k g.B + (s : ℝ) ^ 2 • g.lift k g.R)) t at h
  rw [← hD', ← hF'] at h
  rw [← h hDt hFt] at he
  have ht₂ : t ^ 2 ≤ (s : ℝ) ^ 15 := by
    dsimp [t]
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hs₀ (hs₁.trans (by norm_num)) (by decide)
  have hn := mul_le_mul_of_nonneg_left ht₂
    (show 44 * ((l * g.m * k : ℕ) : ℝ) ≥ 0 by positivity)
  change ((l * g.m * k : ℕ) : ℝ) * (Real.log 2 / 2 - 22 * (s : ℝ) ^ 15) +
      t / 4 * ((F * (P - 1)).trace - Tangent.frobSq (P * D * (1 - P))) ≤ _
  linarith only [he, hn]

end Capacity.GaussianLower
