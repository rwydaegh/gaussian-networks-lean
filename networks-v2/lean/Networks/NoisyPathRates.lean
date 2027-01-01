import Networks.NoisyPath

/-! Block count, codebook sizes and the vanishing packing error. -/

noncomputable section

namespace Networks.NoisyPath

open Real Finset Filter Letters.Packing
open scoped Topology

variable {ι : Type} [Fintype ι] {b n : ℕ} {R δ : ℝ}

/-- The source sends one message through all `b + 1` blocks. -/
abbrev Message (b n : ℕ) (R : ℝ) := Fin (size n (b + 1) (2 * R))

/-- Each relay has its own compression rate, measured in nats per use. -/
abbrev Label (n : ℕ) (r : ℝ) := Fin (size n 1 (2 * r))

theorem message_nonempty (b n : ℕ) (hR : 0 ≤ R) : Nonempty (Message b n R) :=
  size_nonempty n (b + 1) (by positivity)

theorem label_nonempty (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : Nonempty (Label n r) :=
  size_nonempty n 1 (by positivity)

theorem message_card_le (b n : ℕ) (R : ℝ) :
    (Fintype.card (Message b n R) : ℝ) ≤ exp ((n : ℝ) * ((b : ℝ) + 1) * R) := by
  simp only [Message, Fintype.card_fin]
  refine (size_le _ _ _).trans_eq ?_
  push_cast
  congr 1
  ring

theorem label_card_le (n : ℕ) (r : ℝ) :
    (Fintype.card (Label n r) : ℝ) ≤ exp ((n : ℝ) * r) := by
  simpa only [Nat.cast_zero, zero_add, mul_one] using message_card_le 0 n r

theorem label_size_lower (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    exp ((n : ℝ) * r - log 2) ≤ (size n 1 (2 * r) : ℝ) := by
  have hp := size_pos n 1 (by positivity : 0 ≤ 2 * r)
  apply (exp_le_exp.mpr _).trans_eq (exp_log (by positivity : 0 < (size n 1 (2 * r) : ℝ)))
  have h := (log_size_bounds n 1 (by positivity : 0 ≤ 2 * r)).1
  push_cast at h
  linarith

theorem label_card_lower (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    exp ((n : ℝ) * r - log 2) ≤ (Fintype.card (Label n r) : ℝ) := by
  simpa only [Label, Fintype.card_fin] using label_size_lower n hr

theorem tendsto_message (b : ℕ) (hR : 0 ≤ R) :
    Tendsto (fun n => log (Fintype.card (Message b n R) : ℝ) / (((b + 1) * n : ℕ) : ℝ))
      atTop (𝓝 R) := by
  have h := tendsto_size_rate (Nat.succ_pos b) (by positivity : 0 ≤ 2 * R)
  rw [show 2 * R / 2 = R by ring] at h
  simpa only [Message, Fintype.card_fin, Nat.mul_comm (b + 1)] using h

/-- Choose the number of blocks before sending the inner length to infinity. -/
theorem exists_blocks (r : ι → ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ, (∑ i, r i) < ((b : ℝ) + 1) * δ := by
  obtain ⟨b, hb⟩ := exists_nat_gt ((∑ i, r i) / δ)
  exact ⟨b, (div_lt_iff₀ hδ).mp (by linarith)⟩

theorem tendsto_bound (r : ι → ℝ) (hb : (∑ i, r i) < ((b : ℝ) + 1) * δ) :
    Tendsto (bound r δ b) atTop (𝓝 0) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hb))).mul_const
      (((2 : ℝ) ^ Fintype.card ι) ^ (b + 1))
  unfold bound
  simpa only [Function.comp_def, neg_mul, zero_mul] using h

theorem bound_nonneg (r : ι → ℝ) (δ : ℝ) (b n : ℕ) : 0 ≤ bound r δ b n := by
  unfold bound
  positivity

theorem rounded_sum_exp_le [DecidableEq ι] (q : Finset ι → ℝ) (n : ℕ)
    (r : ι → ℝ) (R δ : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ S, R + δ + ∑ i ∈ S, r i ≤ q S)
    (t : Path (fun i => Label n (r i)) (b + 1)) :
    ∑ m : Message b n R, ∑ a, exp (-threshold q n t m a) ≤ bound r δ b n :=
  sum_exp_le q n t r R δ hr hq (fun i => label_card_le n (r i)) (message_card_le b n R)

/-- Leave a strict margin for both covering and packing even on a cut
where every relay index changes. The relay covering means are `c i`
and the packing test means are `p S`. -/
theorem exists_rates (c : ι → ℝ) (p : Finset ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    {R' : ℝ} (hR : R < R') (hp : ∀ S, R' + ∑ i ∈ S, c i ≤ p S) :
    ∃ (δ : ℝ) (r : ι → ℝ) (q : Finset ι → ℝ) (b : ℕ),
      0 < δ ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, c i < r i) ∧
      (∀ S, R + δ + ∑ i ∈ S, r i ≤ q S) ∧ (∀ S, q S < p S) ∧
      (∑ i, r i) < ((b : ℝ) + 1) * δ := by
  let d := (R' - R) / ((Fintype.card ι : ℝ) + 2)
  have hd : 0 < d := div_pos (sub_pos.mpr hR) (by positivity)
  have he : d * ((Fintype.card ι : ℝ) + 2) = R' - R := div_mul_cancel₀ _ (by positivity)
  let r := fun i => c i + d
  let q := fun S : Finset ι => R + d + ∑ i ∈ S, r i
  obtain ⟨b, hb⟩ := exists_blocks r hd
  refine ⟨d, r, q, b, hd, fun i => add_nonneg (hc i) hd.le, fun i => lt_add_of_pos_right _ hd,
    fun _ => le_rfl, ?_, hb⟩
  intro S
  have hcard : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
  have hs := mul_le_mul_of_nonneg_right hcard hd.le
  simp only [q, r, sum_add_distrib, sum_const, nsmul_eq_mul]
  linarith [hp S]

end Networks.NoisyPath
