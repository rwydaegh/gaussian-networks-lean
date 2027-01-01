import Networks.HeatSpectral
import Networks.HeatInterface

/-! Spectral capping bounds for the covariance at one receiver. -/

noncomputable section

namespace Networks.Heat

open scoped MatrixOrder

variable {V ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem scaledCovariance_cap (J : Finset V) {q Q ξ a : ℝ}
    {S : Matrix ι ι ℝ} {C : V → Matrix ι ι ℝ}
    (hξ : 0 ≤ ξ) (ha : 0 ≤ a)
    (hbudget : a * q * (1 + (J.card : ℝ) * ξ) ≤ Q)
    (hS : (q • 1 - S).PosSemidef)
    (hC : ∀ j ∈ J, (q • 1 - C j).PosSemidef) :
    (Q • 1 - a • (S + ∑ j ∈ J, ξ • C j)).PosSemidef := by
  let I : Matrix ι ι ℝ := 1
  have hsum : (∑ j ∈ J, ξ • C j) ≤ ∑ _j ∈ J, ξ • (q • I) :=
    Finset.sum_le_sum fun j hj => Matrix.le_iff.mpr (by
      simpa only [smul_sub] using (hC j hj).smul hξ)
  have hscale : a • (S + ∑ j ∈ J, ξ • C j) ≤ a • (q • I + ∑ _j ∈ J, ξ • (q • I)) :=
    Matrix.le_iff.mpr (by
      simpa only [smul_sub] using
        (Matrix.le_iff.mp (add_le_add (Matrix.le_iff.mpr hS) hsum)).smul ha)
  have heq : a • (q • I + ∑ _j ∈ J, ξ • (q • I)) =
      (a * q * (1 + (J.card : ℝ) * ξ)) • I := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [heq] at hscale
  apply Matrix.le_iff.mp (hscale.trans ?_)
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hbudget)

omit [Fintype ι] in
/-- The receiver's clipped noise term fits the cap used in the scalar score bound. -/
theorem clippedNoise_cap (J : Finset V) {q Q ξ κ t : ℝ}
    {S : Matrix ι ι ℝ} {C : V → Matrix ι ι ℝ}
    (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hbudget : κ * q * (1 + (J.card : ℝ) * ξ) ≤ Q)
    (hS : (q • 1 - S).PosSemidef)
    (hC : ∀ j ∈ J, (q • 1 - C j).PosSemidef) :
    ((t * Q) • 1 - (κ * t) • (S + ∑ j ∈ J, ξ • C j)).PosSemidef := by
  simpa only [smul_sub, smul_smul, mul_comm t κ] using
    (scaledCovariance_cap J hξ hκ hbudget hS hC).smul ht

omit [Fintype ι] in
/-- A cap on each clipped pair supplies the receiver noise cap. -/
theorem clippedNoise_cap_of_pair {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {Δ : ℕ} (hE : Bounded Δ E) (i : V) {q Q ξ κ t : ℝ}
    {C S : V → Matrix ι ι ℝ}
    (hq : 0 ≤ q) (hξ : 0 ≤ ξ) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hbudget : κ * q * (1 + (Δ : ℝ) * ξ) ≤ Q)
    (hC : ∀ j, (C j).PosSemidef) (hS : ∀ j, (S j).PosSemidef)
    (hcap : ∀ j, (q • 1 - (C j + S j)).PosSemidef) :
    ((t * Q) • 1 - (κ * t) • (S i + ∑ j ∈ incoming E i, ξ • C j)).PosSemidef := by
  have hcard : ((incoming E i).card : ℝ) ≤ Δ := by exact_mod_cast hE.indegree i
  have hbudget' : κ * q * (1 + ((incoming E i).card : ℝ) * ξ) ≤ Q :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hcard hξ))
      (mul_nonneg hκ hq)).trans hbudget
  refine clippedNoise_cap (incoming E i) hξ hκ ht hbudget' ?_ (fun j _ => ?_)
  · convert (hcap i).add (hC i) using 1
    abel
  · convert (hcap j).add (hS j) using 1
    abel

/-- The covariance above the receiver cap is controlled by the individual
sender excesses, with the physical weight on each incoming sender. -/
theorem covarianceTail_le (J : Finset V) (i : V) {q Q ξ κ : ℝ}
    {C S : V → Matrix ι ι ℝ} {T : Matrix ι ι ℝ}
    (hC : ∀ j, (C j).PosSemidef) (hS : ∀ j, (S j).PosSemidef)
    (hT : T.PosSemidef) (hξ : 0 ≤ ξ) (hκ : 0 ≤ 2 - κ)
    (hbudget : (2 - κ) * q * (1 + (J.card : ℝ) * ξ) ≤ Q)
    (hupper : ((2 - κ) • (S i + ∑ j ∈ J, ξ • C j) - T).PosSemidef) :
    let w (j : V) := spectralExcess q ((hC j).add (hS j))
    (T - spectralCap Q hT).trace ≤ (2 - κ) * (w i + ∑ j ∈ J, ξ * w j) := by
  let Cb (j : V) := spectralCap q (hC j)
  let Sb := spectralCap q (hS i)
  let B := (2 - κ) • (Sb + ∑ j ∈ J, ξ • Cb j)
  let R := (2 - κ) • ((S i - Sb) + ∑ j ∈ J, ξ • (C j - Cb j))
  have hb : (Q • 1 - B).PosSemidef :=
    scaledCovariance_cap J hξ hκ hbudget (spectralCap_le_identity q (hS i))
      (fun j _ => spectralCap_le_identity q (hC j))
  have hr : R.PosSemidef := ((spectralCap_le q (hS i)).add
    (Matrix.posSemidef_sum J fun j _ => (spectralCap_le q (hC j)).smul hξ)).smul hκ
  have heq : B + R = (2 - κ) • (S i + ∑ j ∈ J, ξ • C j) := by
    dsimp only [B, R]
    simp only [smul_sub, Finset.sum_sub_distrib, ← smul_add]
    congr 1
    abel
  have hsc : (S i - Sb).trace ≤ spectralExcess q ((hC i).add (hS i)) := by
    change (S i - spectralCap q (hS i)).trace ≤ _
    rw [trace_sub_spectralCap]
    exact spectralExcess_mono q (hS i) ((hC i).add (hS i)) (by simpa using hC i)
  have hcc (j : V) : (C j - Cb j).trace ≤ spectralExcess q ((hC j).add (hS j)) := by
    change (C j - spectralCap q (hC j)).trace ≤ _
    rw [trace_sub_spectralCap]
    exact spectralExcess_mono q (hC j) ((hC j).add (hS j)) (by simpa using hS j)
  dsimp only
  rw [trace_sub_spectralCap]
  refine (spectralExcess_le_trace hT hb hr (by simpa only [heq] using hupper)).trans ?_
  dsimp only [R]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hsc (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hcc j) hξ)) hκ

/-- The unweighted neighborhood bound in the heat comparison. -/
theorem covarianceTail_le_neighborhood {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {Δ : ℕ} (hE : Bounded Δ E) (i : V) {q Q ξ κ : ℝ}
    {C S : V → Matrix ι ι ℝ} {T : Matrix ι ι ℝ}
    (hC : ∀ j, (C j).PosSemidef) (hS : ∀ j, (S j).PosSemidef)
    (hT : T.PosSemidef) (hq : 0 ≤ q) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hκ : 0 ≤ 2 - κ)
    (hbudget : (2 - κ) * q * (1 + (Δ : ℝ) * ξ) ≤ Q)
    (hupper : ((2 - κ) • (S i + ∑ j ∈ incoming E i, ξ • C j) - T).PosSemidef) :
    (T - spectralCap Q hT).trace ≤
      (2 - κ) * ∑ j ∈ neighborhood E i, spectralExcess q ((hC j).add (hS j)) := by
  have hcard : ((incoming E i).card : ℝ) ≤ Δ := by exact_mod_cast hE.indegree i
  have hbudget' : (2 - κ) * q * (1 + ((incoming E i).card : ℝ) * ξ) ≤ Q :=
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hcard hξ))
      (mul_nonneg hκ hq)).trans hbudget
  refine (covarianceTail_le (incoming E i) i hC hS hT hξ hκ hbudget' hupper).trans ?_
  rw [neighborhood, Finset.sum_insert (by simpa using hE.loopless i)]
  refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (Finset.sum_le_sum fun j _ => ?_)) hκ
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hξ₁ (spectralExcess_nonneg q ((hC j).add (hS j)))

end Networks.Heat
