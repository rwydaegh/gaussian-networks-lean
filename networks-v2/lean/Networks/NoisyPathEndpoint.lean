import Networks.NoisyPathPower
import Networks.NoisyPathRates

/-!
The block count is fixed before the inner block length grows. One
additional silent block makes the available energy strictly larger than
its mean on the nominal path.
-/

noncomputable section

namespace Networks.NoisyPath

open Real Filter Letters.Packing
open scoped Topology

variable {ι : Type} [Fintype ι] {R δ : ℝ} {b n : ℕ}

def paddedRate (b : ℕ) (R : ℝ) : ℝ := ((b : ℝ) + 1) / ((b : ℝ) + 2) * R

theorem tendsto_paddedRate (R : ℝ) :
    Tendsto (fun b => paddedRate b R) atTop (𝓝 R) := by
  have ht : Tendsto (fun b : ℕ => (b : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)
  rw [sub_zero] at h
  have h' := h.mul_const R
  rw [one_mul] at h'
  refine h'.congr' (Eventually.of_forall fun b => ?_)
  dsimp [paddedRate]
  field_simp
  ring

theorem tendsto_padded_message (b : ℕ) (hR : 0 ≤ R) :
    Tendsto (fun n => log (Fintype.card (Message b n R) : ℝ) / (((b + 2) * n : ℕ) : ℝ))
      atTop (𝓝 (paddedRate b R)) := by
  refine ((tendsto_message b hR).const_mul (((b : ℝ) + 1) / ((b : ℝ) + 2))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

theorem eventually_blocks (r : ι → ℝ) (hδ : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, (∑ i, r i) < ((b : ℝ) + 1) * δ := by
  obtain ⟨b, hb⟩ := exists_blocks r hδ
  filter_upwards [eventually_ge_atTop b] with j hj
  exact hb.trans_le (mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.cast_le.mpr hj) _) hδ.le)

/-- An ensemble need only deliver nominal codes. The risk charges decoding
errors and energy overruns under their own true message and noise law. -/
theorem achievable_of_risk (H : FullRelayChannel ι) (hR : 0 ≤ R)
    (codes : ∀ᶠ b : ℕ in atTop, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∃ c : RelayCode ι ((b + 1) * n),
        Fintype.card c.M = Fintype.card (Message b n R) ∧
        risk c H (((b + 2) * n : ℕ) : ℝ) ≤ E n) :
    H.achievable R := by
  refine ⟨hR, fun ε hε N => ?_⟩
  obtain ⟨b, ⟨E, hE, hcodes⟩, hb⟩ :=
    (codes.and ((tendsto_paddedRate R).eventually (lt_mem_nhds (sub_lt_self R hε)))).exists
  obtain ⟨n, ⟨c, hc, hce⟩, hn, hN, he, hr⟩ :=
    (hcodes.and ((eventually_gt_atTop 0).and ((eventually_ge_atTop N).and
      ((hE.eventually (gt_mem_nhds hε)).and
        ((tendsto_padded_message b hR).eventually (lt_mem_nhds hb)))))).exists
  have hk : (b + 1) * n ≤ (b + 2) * n := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨d, hp, hd, he'⟩ := exists_peak c H hk
  refine ⟨(b+2)*n, by positivity, hN.trans (Nat.le_mul_of_pos_left _ (by omega)),
    d, hp, ?_, he'.trans (hce.trans he.le)⟩
  rw [RelayCode.rate, hd, hc]
  exact hr.le

/-- A fixed positive gap above the proposed source rate pays for all
terminal indices when the number of active blocks is large enough. -/
theorem achievable_of_packing (H : FullRelayChannel ι) (hR : 0 ≤ R)
    (r : ι → ℝ) (hδ : 0 < δ)
    (codes : ∀ b : ℕ, (∑ i, r i) < ((b : ℝ) + 1) * δ →
      ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∃ c : RelayCode ι ((b + 1) * n),
        Fintype.card c.M = Fintype.card (Message b n R) ∧
        risk c H (((b + 2) * n : ℕ) : ℝ) ≤ E n + bound r δ b n) :
    H.achievable R := by
  apply achievable_of_risk H hR
  filter_upwards [eventually_blocks r hδ] with b hb
  obtain ⟨E, hE, hc⟩ := codes b hb
  exact ⟨fun n => E n + bound r δ b n, by simpa using hE.add (tendsto_bound r hb), hc⟩

end Networks.NoisyPath
