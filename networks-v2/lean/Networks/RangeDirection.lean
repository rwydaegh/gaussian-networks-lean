import Networks.RangeVertical

/-! From the nominal price tolerances to an actual supporting direction. -/

noncomputable section

namespace Networks.Range

open Filter Set
open scoped Topology

private theorem ratio_error {μ s p x : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hx : 1 / 2 ≤ x) (hx' : x ≤ 3 / 4)
    (hs : |s - μ| ≤ μ^3 / 4096) (hp : |p - μ * (x / 16)| ≤ μ^3 / 4096) :
    0 < s ∧ 0 < p ∧ |p / s - x / 16| ≤ μ^2 / 1024 := by
  have hm : μ^3 ≤ μ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hμ.le (pow_le_one₀ hμ.le hμ1)
  have hs' : μ / 2 ≤ s := by linarith [(abs_le.mp hs).1]
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by
    have := mul_le_mul_of_nonneg_left hx hμ.le
    linarith [(abs_le.mp hp).1]
  refine ⟨hs0,hp0,?_⟩
  have hx1 : |x / 16| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_sub' hs0.ne', abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  have he : |(s - μ) * (x / 16)| ≤ μ^3 / 4096 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx1).trans hs
  have hu := mul_le_mul_of_nonneg_left hs' (sq_nonneg μ)
  rw [abs_le]
  obtain ⟨hl,hh⟩ := abs_le.mp he
  obtain ⟨hl',hh'⟩ := abs_le.mp hp
  constructor <;> linarith

theorem nominal_direction {a B C₀ : ℝ} (ha : 0 < a) {L : ℕ} (hL : 0 < L) :
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h →
      ∀ v : Vertical, v.Nominal L h a B C₀ →
      ∀ p : Fin 8 → ℝ,
      (∀ i, |p i - gridMu h * (gridIndexPoint q i / 16)| ≤ (gridMu h)^8) →
      let s := fixedPrice v.P v.Q (v.rank L h (programTop q))
      0 < s ∧ (∀ i, 0 < p i) ∧ (∑ i, p i) + s ≤ 18 * gridMu h ∧
        ∀ x ∈ programBody,
          gridFunctional (fun i => p i / s) x ≤
            gridFunctional (fun i => p i / s) (gridSegmentPoint q (programTop q)) := by
  have ht : Tendsto (fun h => 2 / a * (gridMu h)^2 + (gridMu h)^5) atTop (𝓝 0) := by
    simpa using ((Vertical.gridMu_zero.pow 2).const_mul (2/a)).add (Vertical.gridMu_zero.pow 5)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4096))]
    with h he
  intro q hq v hv p hp
  let μ := gridMu h
  have hμ : 0 < μ := gridMu_pos h
  have hμ1 : μ ≤ 1 := by simpa [gridMu,μ] using gridMu_antitone (Nat.zero_le h)
  let s := fixedPrice v.P v.Q (v.rank L h (programTop q))
  have hs : |s - μ| ≤ 2 / a * μ^5 + μ^8 :=
    Vertical.price_near hL ha hv (height_mem_Icc _ _)
  have he' : 2 / a * μ^5 + μ^8 ≤ μ^3 / 4096 := by
    calc
      _ = (2/a * μ^2 + μ^5) * μ^3 := by ring
      _ ≤ (1/4096) * μ^3 := mul_le_mul_of_nonneg_right he.le (by positivity)
      _ = _ := by ring
  have h8 : μ^8 ≤ μ^3 / 4096 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2/a * μ^5)).trans he'
  have hc (i : Fin 8) :=
    ratio_error hμ hμ1 (gridPoint_mem_Icc _ q.1.2 q.2 i).1
      (gridPoint_mem_Icc _ q.1.2 q.2 i).2 (hs.trans he') ((hp i).trans h8)
  have hsmall : μ^3 / 4096 ≤ μ := by
    have hu : μ^3 ≤ μ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hμ.le (pow_le_one₀ hμ.le hμ1)
    linarith
  have hsum : (∑ i, p i) ≤ 8 * (2 * μ) := by
    calc
      _ ≤ ∑ _i : Fin 8, 2 * μ := by
        apply Finset.sum_le_sum
        intro i _
        have hh : gridIndexPoint q i ≤ 3 / 4 := (gridPoint_mem_Icc _ q.1.2 q.2 i).2
        have hpi : p i - μ * (gridIndexPoint q i / 16) ≤ μ :=
          (abs_le.mp (((hp i).trans h8).trans hsmall)).2
        linarith [mul_le_mul_of_nonneg_left hh hμ.le]
      _ = _ := by simp
  have hbound : (∑ i, p i) + s ≤ 18 * μ := by
    linarith [(abs_le.mp ((hs.trans he').trans hsmall)).2]
  refine ⟨(hc 0).1,fun i => (hc i).2.1,hbound,?_⟩
  apply (supported_top q).2
  rw [hq]
  change (∑ i, (p i / s - gridIndexPoint q i / 16)^2) ≤ (μ^2 / 4 / 64)^2
  calc
    _ ≤ ∑ _i : Fin 8, (μ^2 / 1024)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc i).2.2 2
    _ = 8 * (μ^2 / 1024)^2 := by simp
    _ ≤ _ := by nlinarith only [show 0 ≤ μ^4 by positivity]

end Networks.Range

