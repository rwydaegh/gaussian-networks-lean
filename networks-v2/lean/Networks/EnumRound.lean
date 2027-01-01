import Networks.EnumBoxMargins

/-!
For each received coordinate, a uniform error bound depends on the
absolute sum of the incident gains. Inward rounding on each transmitted
coordinate preserves the energy budget on every path.
-/
noncomputable section

namespace Networks.Enum

open Letters.Channel

variable {ι : Type} [Fintype ι] {n : ℕ}

def input (H : FullRelayChannel ι) (c : RelayCode ι n) (w : c.Sample) :
    Option ι → Space n
  | none => c.send w.1.1
  | some i => H.toRelayChannel.transmit c i w.1

def output (H : FullRelayChannel ι) (c : RelayCode ι n) (w : c.Sample) :
    Option ι → Space n
  | none => H.received c w
  | some i => H.toRelayChannel.observed c i w.1

def coeff (H : FullRelayChannel ι) : Option ι → Option ι → ℚ
  | none, none => H.direct
  | none, some j => H.sink j
  | some i, none => H.source i
  | some i, some j => H.gain i j

theorem output_eq (H : FullRelayChannel ι) (c : RelayCode ι n) (w : c.Sample)
    (i : Option ι) (t : Fin n) :
    output H c w i t =
      (∑ j, (coeff H i j : ℝ) * input H c w j t) + noise w i t := by
  cases i <;>
    simp [output, input, coeff, noise, Fintype.sum_option, FullRelayChannel.received,
      FullRelayChannel.signal, RelayChannel.signal, RelayChannel.observed,
      WithLp.ofLp_sum, Finset.sum_apply]

theorem mean_eq (H : FullRelayChannel ι) (p : Path ι n) (i : Option ι) (t : Fin n) :
    (mean H p i t : ℝ) = ∑ j, (coeff H i j : ℝ) * (p.sent j t : ℝ) := by
  cases i <;> simp [mean, coeff, Fintype.sum_option]

def normBound (H : FullRelayChannel ι) : ℝ :=
  (∑ i, ∑ j, |(coeff H i j : ℝ)|) + 1

theorem normBound_pos (H : FullRelayChannel ι) : 0 < normBound H := by
  unfold normBound
  positivity

theorem row_le (H : FullRelayChannel ι) (i : Option ι) :
    ∑ j, |(coeff H i j : ℝ)| ≤ normBound H := by
  refine le_trans (Finset.single_le_sum (f := fun i => ∑ j, |(coeff H i j : ℝ)|)
    (fun _ _ => by positivity) (Finset.mem_univ i)) ?_
  exact le_add_of_nonneg_right zero_le_one

def roundPath (H : FullRelayChannel ι) (c : RelayCode ι n) (k : Fin n → ℕ)
    (w : c.Sample) (lo hi : Option ι × Fin n → ℚ) : Path ι n where
  msg := (Fintype.equivFin c.M w.1.1).val
  sent i t := q (k t) (input H c w i t)
  lo i t := lo (i,t)
  hi i t := hi (i,t)

variable {H : FullRelayChannel ι} {c : RelayCode ι n} {k : Fin n → ℕ}
    {w : c.Sample} {lo hi : Option ι × Fin n → ℚ}

theorem round_energy (hp : c.peak) (i : Option ι) :
    ∑ t, (roundPath H c k w lo hi).sent i t ^ 2 ≤ (n : ℚ) := by
  have he : ‖input H c w i‖ ^ 2 ≤ (n : ℝ) := by
    cases i with
    | none => exact hp.1 _
    | some i =>
      rw [input, H.toRelayChannel.transmit_eq]
      exact hp.2 i _
  rw [EuclideanSpace.real_norm_sq_eq] at he
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_sum, Rat.cast_natCast]
  refine le_trans (Finset.sum_le_sum ?_) he
  intro t _
  rw [Rat.cast_pow]
  exact sq_le_sq.mpr (q_abs _ _)

theorem round_error (i : Option ι) (t : Fin n) {r : ℝ}
    (hk : 1 / ((k t : ℝ) + 1) < r / 4 / normBound H) :
    |(mean H (roundPath H c k w lo hi) i t : ℝ) + noise w i t -
      output H c w i t| ≤ r / 4 := by
  rw [mean_eq, output_eq, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(coeff H i j : ℝ)| * (1 / ((k t : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (q_error _ _) (abs_nonneg _)
    _ = (∑ j, |(coeff H i j : ℝ)|) * (1 / ((k t : ℝ) + 1)) := by
      rw [Finset.sum_mul]
    _ ≤ normBound H * (1 / ((k t : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (row_le H i) (by positivity)
    _ ≤ _ := by
      rw [mul_comm]
      exact ((lt_div_iff₀ (normBound_pos H)).mp hk).le

end Networks.Enum
