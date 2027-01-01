import Networks.CutIndex
import Networks.CutUpper
import Networks.GapScale
import Mathlib.Data.Rat.Floor

/-! Rational evaluation of the minimum independent-input Gaussian cut and the
size-dependent branch between the two approximation estimates. -/

namespace Networks.FullRelayChannel

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (H : FullRelayChannel ι)

/-- The determinant of the output covariance for independent unit Gaussian inputs. -/
def cutDet (S : Finset ι) : ℚ :=
  (1 + H.crossing S * (H.crossing S)ᵀ).det

theorem cast_cutDet (S : Finset ι) :
    (H.cutDet S : ℝ) = (1 + H.realCrossing S * (H.realCrossing S)ᵀ).det := by
  change Rat.castHom ℝ (H.cutDet S) = _
  rw [cutDet, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_add (Rat.castHom ℝ) (map_add _),
    Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _),
    Matrix.map_mul, transpose_map]
  rfl

theorem one_le_cutDet (S : Finset ι) : 1 ≤ H.cutDet S := by
  have h : (1 : ℝ) ≤ (H.cutDet S : ℝ) := by
    rw [H.cast_cutDet S]
    let e := (Fintype.equivFin (CutIndex.Input S)).symm
    let f := (Fintype.equivFin (CutIndex.Output S)).symm
    let B := (H.realCrossing S).submatrix f e
    rw [← CutIndex.det_gram_submatrix (H.realCrossing S) e f]
    apply Capacity.Channel.det_noise_ge_one
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  exact_mod_cast h

private def cutDetValues : Finset ℚ := (CutIndex.cuts ι).image H.cutDet

private theorem cutDetValues_nonempty : H.cutDetValues.Nonempty :=
  ⟨H.cutDet ∅, Finset.mem_image_of_mem _ (CutIndex.mem_cuts ∅)⟩

/-- The determinant minimum can be evaluated with rational arithmetic. -/
def minCutDet : ℚ := H.cutDetValues.min' H.cutDetValues_nonempty

theorem exists_minCutDet : ∃ S : Finset ι, H.minCutDet = H.cutDet S := by
  obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.min'_mem _ H.cutDetValues_nonempty)
  exact ⟨S, hS.symm⟩

theorem minCutDet_le (S : Finset ι) : H.minCutDet ≤ H.cutDet S :=
  Finset.min'_le H.cutDetValues _ (Finset.mem_image_of_mem _ (CutIndex.mem_cuts S))

theorem one_le_minCutDet : 1 ≤ H.minCutDet := by
  obtain ⟨S, hS⟩ := H.exists_minCutDet
  rw [hS]
  exact H.one_le_cutDet S

/-- The value of one independent-input cut in bits per use. -/
noncomputable def cutBits (S : Finset ι) : ℝ := Real.logb 2 (H.cutDet S : ℝ) / 2

/-- The minimum over cuts of the independent-input Gaussian value in bits per use. -/
noncomputable def independentBits : ℝ := Real.logb 2 (H.minCutDet : ℝ) / 2

theorem independentBits_le (S : Finset ι) : H.independentBits ≤ H.cutBits S := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast zero_lt_one.trans_le H.one_le_minCutDet)
    (by exact_mod_cast H.minCutDet_le S)

theorem exists_independentBits_eq : ∃ S : Finset ι, H.independentBits = H.cutBits S := by
  obtain ⟨S, hS⟩ := H.exists_minCutDet
  exact ⟨S, by rw [independentBits, cutBits, hS]⟩

/-- Round the logarithm of the rational determinant upward in half-bit steps. -/
def roundedIndependentBits : ℚ := (Nat.clog 2 ⌈H.minCutDet⌉₊ : ℚ) / 2

theorem roundedIndependentBits_spec :
    H.independentBits ≤ (H.roundedIndependentBits : ℝ) ∧
      (H.roundedIndependentBits : ℝ) ≤ H.independentBits + 1 / 2 := by
  let d := H.minCutDet
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast H.one_le_minCutDet
  have hceil : ⌈(d : ℝ)⌉₊ = ⌈d⌉₊ := by
    apply le_antisymm
    · apply Nat.ceil_le.mpr
      exact_mod_cast Nat.le_ceil d
    · apply Nat.ceil_le.mpr
      exact_mod_cast Nat.le_ceil (d : ℝ)
  have he := Real.ceil_logb_natCast (b := 2) (zero_le_one.trans hd)
  rw [Int.clog_of_one_le_right 2 hd, hceil] at he
  norm_num only [Nat.cast_ofNat] at he
  have h₁ := Int.le_ceil (Real.logb 2 (d : ℝ))
  have h₂ := Int.ceil_lt_add_one (Real.logb 2 (d : ℝ))
  rw [he, Int.cast_natCast] at h₁ h₂
  simp only [roundedIndependentBits, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  change Real.logb 2 (d : ℝ) / 2 ≤ (Nat.clog 2 ⌈d⌉₊ : ℝ) / 2 ∧
    (Nat.clog 2 ⌈d⌉₊ : ℝ) / 2 ≤ Real.logb 2 (d : ℝ) / 2 + 1 / 2
  constructor <;> linarith

/-- Use the rounded cut value when the node bound is smaller, and zero otherwise. -/
def estimateBits (G : ℕ) : ℚ :=
  if H.nodeCount ≤ Nat.clog 2 (1 + H.nodeCount * G ^ 2) then H.roundedIndependentBits else 0

/-- Error accounting for the two branches. `C` is in bits per use. -/
theorem estimateBits_error {G : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hsource : C ≤ Real.logb 2 (1 + (H.nodeCount : ℝ) * (G : ℝ) ^ 2) / 2)
    (hupper : C ≤ H.independentBits + (H.nodeCount : ℝ) / 2)
    (hlower : H.independentBits - (H.nodeCount : ℝ) / 2 ≤ C) :
    |(H.estimateBits G : ℝ) - C| ≤ (GapScale.scale H.nodeCount G : ℝ) / 2 + 1 / 2 := by
  unfold estimateBits GapScale.scale
  split
  · rename_i h
    rw [min_eq_left h]
    obtain ⟨h₁, h₂⟩ := H.roundedIndependentBits_spec
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rename_i h
    rw [min_eq_right (not_le.mp h).le]
    norm_num only [Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hC]
    have hb := Nat.le_ceil (Real.logb 2 ((1 + H.nodeCount * G ^ 2 : ℕ) : ℝ))
    have he := Real.natCeil_logb_natCast 2 (1 + H.nodeCount * G ^ 2)
    norm_num only [Nat.cast_ofNat] at he
    rw [he] at hb
    push_cast at hb
    linarith

end Networks.FullRelayChannel
