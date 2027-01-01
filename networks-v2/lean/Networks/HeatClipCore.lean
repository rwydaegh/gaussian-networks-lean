import Networks.LupinDraft

/-! Auxiliary bounds for covariance clipping in the small-signal window. -/

noncomputable section

namespace Networks.HeatClip

open Matrix
open scoped MatrixOrder BigOperators

variable {V d : Type*} [Fintype V] [DecidableEq V] [Fintype d]

/-- A signed covariance perturbation represented by two positive matrices. -/
def TraceBound (X : Matrix d d ℝ) (v : ℝ) : Prop :=
  ∃ A B, A.PosSemidef ∧ B.PosSemidef ∧ X = A - B ∧ A.trace + B.trace ≤ v

namespace TraceBound

theorem weaken {X : Matrix d d ℝ} {a b : ℝ} (h : TraceBound X a) (hab : a ≤ b) :
    TraceBound X b := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := h
  exact ⟨A, B, hA, hB, he, ht.trans hab⟩

theorem abs_trace_le {X : Matrix d d ℝ} {a : ℝ} (h : TraceBound X a) :
    |X.trace| ≤ a := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := h
  rw [he, Matrix.trace_sub, abs_le]
  constructor <;> linarith only [hA.trace_nonneg, hB.trace_nonneg, ht]

theorem zero : TraceBound (0 : Matrix d d ℝ) 0 := by
  exact ⟨0, 0, PosSemidef.zero, PosSemidef.zero, by simp, by simp⟩

theorem add {X Y : Matrix d d ℝ} {a b : ℝ} (hx : TraceBound X a) (hy : TraceBound Y b) :
    TraceBound (X + Y) (a + b) := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := hx
  obtain ⟨C, D, hC, hD, hf, hu⟩ := hy
  refine ⟨A + C, B + D, hA.add hC, hB.add hD, ?_, ?_⟩
  · rw [he, hf]
    abel
  · simp only [Matrix.trace_add]
    linarith only [ht, hu]

theorem smul {X : Matrix d d ℝ} {a k : ℝ} (h : TraceBound X a) (hk : 0 ≤ k) :
    TraceBound (k • X) (k * a) := by
  obtain ⟨A, B, hA, hB, he, ht⟩ := h
  refine ⟨k • A, k • B, hA.smul hk, hB.smul hk, ?_, ?_⟩
  · rw [he, smul_sub]
  · simpa only [Matrix.trace_smul, smul_eq_mul, mul_add] using
      mul_le_mul_of_nonneg_left ht hk

theorem sum {J : Type*} (s : Finset J) (H : J → Matrix d d ℝ) (a : J → ℝ)
    (h : ∀ i ∈ s, TraceBound (H i) (a i)) : TraceBound (∑ i ∈ s, H i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : TraceBound (0 : Matrix d d ℝ) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end TraceBound

/-- A weighted incoming sum is controlled by its maximum outgoing multiplicity. -/
theorem sum_weighted_incoming_le (I : V → Finset V) {w : V → ℝ} {ξ Δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hξ : 0 ≤ ξ)
    (hΔ : ∀ j, ((Finset.univ.filter fun i => j ∈ I i).card : ℝ) ≤ Δ) :
    (∑ i, (w i + ξ * ∑ j ∈ I i, w j)) ≤ (1 + ξ * Δ) * ∑ i, w i := by
  classical
  have hinter : (∑ i, ∑ j ∈ I i, w j) =
      ∑ j, ((Finset.univ.filter fun i => j ∈ I i).card : ℝ) * w j := by
    calc
      _ = ∑ i, ∑ j : V, if j ∈ I i then w j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      _ = ∑ j : V, ∑ i : V, if j ∈ I i then w j else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hinter, add_mul, one_mul, mul_assoc ξ Δ]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hξ
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hΔ i) (hw i)

/-- The window puts the two sender prices within a common O(t) interval. -/
theorem prices_close {r c z T t : ℝ}
    (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 100) (hr₀ : 1 - t ≤ r) (hr₁ : r ≤ 1)
    (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1 / 100)
    (hc : |c / r - T| ≤ t ^ 2 * T) (hz : |z - T| ≤ t ^ 2 * T) :
    |(r + c)⁻¹ - (1 + T)⁻¹| ≤ 6 * t ∧ |(1 + z)⁻¹ - (1 + T)⁻¹| ≤ 6 * t := by
  have hr : 0 < r := by linarith only [hr₀, ht₁]
  have hs : t ^ 2 * T ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith only [ht₁]) ht
    have h₂ := mul_le_mul_of_nonneg_left (show T ≤ 1 by linarith only [hT₁]) (sq_nonneg t)
    nlinarith only [h₁, h₂]
  have hcr : c = r * (c / r) := by field_simp [hr.ne']
  have hcd : |r + c - (1 + T)| ≤ 3 * t := by
    have h₁ : |r * (c / r - T)| ≤ t := by
      rw [abs_mul, abs_of_nonneg hr.le]
      calc
        _ ≤ r * t := mul_le_mul_of_nonneg_left (hc.trans hs) hr.le
        _ ≤ t := by simpa using mul_le_mul_of_nonneg_right hr₁ ht
    have h₂ : |(r - 1) * (1 + T)| ≤ 2 * t := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + T by linarith only [hT₀]),
        abs_of_nonpos (sub_nonpos.mpr hr₁)]
      calc
        _ ≤ t * (1 + T) := mul_le_mul_of_nonneg_right (by linarith only [hr₀]) (by positivity)
        _ ≤ 2 * t := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith only [hT₁]) ht
    rw [show r + c - (1 + T) = r * (c / r - T) + (r - 1) * (1 + T) by
      linear_combination hcr]
    linarith only [abs_add_le (r * (c / r - T)) ((r - 1) * (1 + T)), h₁, h₂]
  have hzd : |1 + z - (1 + T)| ≤ 3 * t := by
    rw [show 1 + z - (1 + T) = z - T by ring]
    linarith only [hz.trans hs, ht]
  have invBound (a : ℝ) (ha : |a - (1 + T)| ≤ 3 * t) : |a⁻¹ - (1 + T)⁻¹| ≤ 6 * t := by
    have hb : 0 < 1 + T := by linarith only [hT₀]
    have ha₂ : 1 / 2 ≤ a := by linarith only [(abs_le.mp ha).1, ht₁, hT₀]
    have hp : 0 < a * (1 + T) := mul_pos (by linarith only [ha₂]) hb
    have hprod : 1 / 2 ≤ a * (1 + T) := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + T by linarith only [hT₀])
        (show 0 ≤ a by linarith only [ha₂])
      linarith only [hh, ha₂]
    rw [show a⁻¹ - (1 + T)⁻¹ = (1 + T - a) / (a * (1 + T)) by
      field_simp [show a ≠ 0 by linarith only [ha₂], hb.ne'],
      abs_div, abs_of_pos hp, abs_sub_comm]
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 6 * t by positivity)
    linarith only [ha, hh]
  exact ⟨invBound _ hcd, invBound _ hzd⟩

open Lupin in
/-- The fixed-noise score gain after the residual log determinants are compared. -/
theorem gaussianScore_fixed_noise {C S C' S' Z : Matrix d d ℝ} [DecidableEq d]
    {r α β T t w : ℝ} (ht : 0 ≤ t) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1 / 100)
    (hD : (C + S).PosSemidef)
    (hcap : C' + S' = spectralCap (1 / 10) hD)
    (hw : w = (C + S - spectralCap (1 / 10) hD).trace) (hw₀ : 0 ≤ w)
    (hα : |α - (1 + T)⁻¹| ≤ 6 * t) (hβ : |β - (1 + T)⁻¹| ≤ 6 * t)
    (hC : TraceBound (C - C') (3 * w)) (hS : TraceBound (S - S') (3 * w))
    (hres : (Real.log (r • 1 + C + Z).det - Real.log (1 + C).det) -
      (Real.log (r • 1 + C' + Z).det - Real.log (1 + C').det) ≤ 6 * t * w) :
    gaussianScore r α β C S Z ≤ gaussianScore r α β C' S' Z - (1 / 16) * w + 42 * t * w := by
  let p := (1 + T)⁻¹
  have hp : (1 / 16 : ℝ) ≤ p - (1 + 1 / 10)⁻¹ := by
    have hl := inv_anti₀ (show 0 < 1 + T by positivity)
      (show 1 + T ≤ 1 + 1 / 100 by linarith only [hT₁])
    dsimp [p]
    norm_num at hl ⊢
    linarith only [hl]
  have hgain := spectralCap_gain hD (by norm_num : (0 : ℝ) ≤ 1 / 10) p
  rw [← hw, ← hcap] at hgain
  simp only [← add_assoc, Matrix.trace_add] at hgain
  have hcost (a b : ℝ) (ha : |a| ≤ 6 * t) (hb : |b| ≤ 3 * w) :
      -(a * b) ≤ 18 * t * w := by
    calc
      _ ≤ |a * b| := neg_le_abs _
      _ = |a| * |b| := abs_mul _ _
      _ ≤ (6 * t) * (3 * w) := mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hc := hC.abs_trace_le
  have hs := hS.abs_trace_le
  rw [Matrix.trace_sub] at hc hs
  have hpriceC := hcost (α - p) (C.trace - C'.trace) hα hc
  have hpriceS := hcost (β - p) (S.trace - S'.trace) hβ hs
  unfold gaussianScore
  linarith only [hgain, hres, hpriceC, hpriceS, mul_le_mul_of_nonneg_right hp hw₀]

/-- Sum the fixed-noise gain and the interference-change error over the graph. -/
theorem sum_clipping_gain (I : V → Finset V) {w f g : V → ℝ} {ξ Δ t : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hξ : 0 ≤ ξ)
    (hΔ : ∀ j, ((Finset.univ.filter fun i => j ∈ I i).card : ℝ) ≤ Δ)
    (ht : 0 ≤ t) (hsmall : (42 + 10 * (1 + ξ * Δ)) * t ≤ 1 / 32)
    (hlocal : ∀ i, f i ≤ g i - (1 / 16) * w i + 42 * t * w i +
      10 * t * (w i + ξ * ∑ j ∈ I i, w j)) :
    (∑ i, f i) ≤ (∑ i, g i) - (1 / 32) * ∑ i, w i := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hg := mul_le_mul_of_nonneg_left (sum_weighted_incoming_le I hw hξ hΔ)
    (show 0 ≤ 10 * t by positivity)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hg
  have he := mul_le_mul_of_nonneg_right hsmall (Finset.sum_nonneg (s := Finset.univ) fun i _ => hw i)
  linarith only [hs, hg, he]

end Networks.HeatClip
