import Capacity.PortAssign

/-! The losing-trace form of the port loss for complete projective measurements. -/

namespace Networks.GameLoss

open Matrix BigOperators
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

abbrev Point {d : ℕ} {κ : ℝ} (P : Capacity.PortData 16 d κ) := Σ x, P.U x

variable {d k : ℕ} {κ : ℝ}

abbrev move (P : Capacity.PortData 16 d κ) (g : Fin d) (p : Point P) : Point P :=
  ⟨p.1, P.move g p.1 p.2⟩

local notation "Mat" k => Matrix (Fin k) (Fin k) ℝ

/-- The total trace of distinct answers at the two points. -/
def mismatch {X : Type*} (Q : X → Fin 16 → Mat k) (p q : X) : ℝ :=
  ∑ a, ∑ b ∈ Finset.univ.erase a, (Q p a * Q q b).trace

/-- The sum of the port-test and consistency-test losses per matrix coordinate. -/
def total (P : Capacity.PortData 16 d κ) (Q : Point P → Fin 16 → Mat k) : ℝ :=
  (Capacity.Ports.testTotal P.game Q + ∑ g, ∑ p, mismatch Q p (move P g p)) / k

/-- Loss per point supplied by the port soundness estimate. -/
def gap (κ value : ℝ) : ℝ := 8 * Capacity.Ports.gapConstant 16 κ value (42 * 16)

theorem gap_pos {value : ℝ} (hκ : 0 < κ) (hv : 0 < value) : 0 < gap κ value := by
  unfold gap
  exact mul_pos (by norm_num) (Capacity.Ports.gapConstant_pos (by norm_num) hκ hv (by norm_num))

private theorem norm_sq_eq_trace (M : Mat k) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

private theorem projection_diff (A B : Mat k) (hA : Capacity.Edge.IsProjection A)
    (hB : Capacity.Edge.IsProjection B) :
    ‖A - B‖ ^ 2 = A.trace + B.trace - 2 * (A * B).trace := by
  rw [norm_sq_eq_trace]
  simp only [transpose_sub, hA.1, hB.1, sub_mul, mul_sub, hA.2, hB.2, trace_sub,
    trace_mul_comm B A]
  ring

/-- Completeness expresses the disagreement trace as the complement of the agreement trace. -/
theorem mismatch_eq_trace_sub {X : Type*} (Q : X → Fin 16 → Mat k) (p q : X)
    (hp : (∑ a, Q p a) = 1) (hq : (∑ a, Q q a) = 1) :
    mismatch Q p q = (1 : Mat k).trace - ∑ a, (Q p a * Q q a).trace := by
  apply eq_sub_of_add_eq
  unfold mismatch
  rw [← hp, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Matrix.trace_sum,
    ← Finset.mul_sum, hq, mul_one]

/-- The sum of squared distances between corresponding projections equals twice the
    disagreement trace on the pair of questions. -/
theorem sum_sq_norm_eq_two_mul_mismatch {X : Type*} (Q : X → Fin 16 → Mat k) (p q : X)
    (hp : ∀ a, Capacity.Edge.IsProjection (Q p a))
    (hq : ∀ a, Capacity.Edge.IsProjection (Q q a))
    (hcp : (∑ a, Q p a) = 1) (hcq : (∑ a, Q q a) = 1) :
    (∑ a, ‖Q p a - Q q a‖ ^ 2) = 2 * mismatch Q p q := by
  have trace_complete (x : X) (hx : (∑ a, Q x a) = 1) :
      (∑ a, (Q x a).trace) = (1 : Mat k).trace := by
    rw [← Matrix.trace_sum, hx]
  simp_rw [fun a => projection_diff (Q p a) (Q q a) (hp a) (hq a)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    trace_complete p hcp, trace_complete q hcq, mismatch_eq_trace_sub Q p q hcp hcq]
  ring

/-- For complete projective measurements the port loss is twice the normalized
    sum of losing traces. -/
theorem ports_loss_eq_two_mul_total (P : Capacity.PortData 16 d κ)
    (Q : Point P → Fin 16 → Mat k) (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a))
    (hcomplete : ∀ p, (∑ a, Q p a) = 1) :
    Capacity.Ports.loss P.game P.move Q = 2 * total P Q := by
  have hc : Capacity.Ports.consistency P.move Q = 2 * ∑ g, ∑ p, mismatch Q p (move P g p) := by
    change (∑ g, ∑ p, ∑ a, ‖Q p a - Q (move P g p) a‖ ^ 2) = _
    simp_rw [fun (g : Fin d) (p : Point P) =>
      sum_sq_norm_eq_two_mul_mismatch Q p (move P g p) (hQ p) (hQ _) (hcomplete p) (hcomplete _),
      ← Finset.mul_sum]
  unfold Capacity.Ports.loss Capacity.Ports.rawLoss total
  rw [hc, Fintype.card_fin]
  simp only [Capacity.Ports.defect, hcomplete, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_add]
  ring

/-- Soundness bounds the loss below by a uniform positive constant times the number of points. -/
theorem total_ge_of_sound (P : Capacity.PortData 16 d κ) {value : ℝ}
    (hκ : 0 < κ) (hv : 0 < value) (hs : P.Sound value) (hk : 0 < k)
    (Q : Point P → Fin 16 → Mat k) (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a))
    (hcomplete : ∀ p, (∑ a, Q p a) = 1) :
    gap κ value * (Fintype.card (Point P) : ℝ) ≤ total P Q := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : Nonempty (Fin P.tests) := ⟨⟨0, P.tests_pos⟩⟩
  let _ : ∀ x, Nonempty (P.U x) := fun x => ⟨⟨0, P.copies_pos x⟩⟩
  have h := Capacity.Ports.loss_ge_of_soundness P.game P.move Q hQ κ value (42 * 16) hκ hv
    (by norm_num) (P.gap k) (hs k hk) (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using P.budget)
  rw [ports_loss_eq_two_mul_total P Q hQ hcomplete] at h
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  unfold gap
  linarith only [h]

/-- A perfect strategy on the questions gives complete projective measurements on the ports
    with zero total loss. -/
theorem exists_zero_of_perfect (P : Capacity.PortData 16 d κ) (h : P.Perfect) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Point P → Fin 16 → Mat k,
      (∀ p a, Capacity.Edge.IsProjection (Q p a)) ∧ (∀ p, (∑ a, Q p a) = 1) ∧ total P Q = 0 := by
  obtain ⟨k, hk, E, hE, hcomplete, htest⟩ := h
  let Q : Point P → Fin 16 → Mat k := fun p a => E p.1 a
  have hp (p : Point P) (a : Fin 16) := hE p.1 a
  have hc (p : Point P) := hcomplete p.1
  refine ⟨k, hk, Q, hp, hc, ?_⟩
  have hz : Capacity.Ports.loss P.game P.move Q = 0 := by
    simp [Q, Capacity.Ports.loss, Capacity.Ports.rawLoss, Capacity.Ports.defect,
      Capacity.Ports.consistency, hcomplete, htest]
  rw [ports_loss_eq_two_mul_total P Q hp hc] at hz
  linarith only [hz]

end
end Networks.GameLoss
