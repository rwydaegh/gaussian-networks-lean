import Networks.MatrixCompress
import Networks.MatrixBlocks
import Networks.SeedRepair

/-! Simultaneous repair of the readout bits and the claim on a clock level. -/

noncomputable section

namespace Networks.MatrixRepair

open Matrix MatrixClock MatrixBlocks
open scoped BigOperators Matrix Matrix.Norms.Frobenius
variable {N m : ℕ}

/-- The dimension-independent cost of repairing all bits and the claim. -/
def repairFactor (m : ℕ) : ℝ := 4 + 1700 * (m + 1 : ℝ) ^ 2

/-- A repaired family, with the claim included in the simultaneous repair. -/
structure Rounded (X : Fin m → Mat N) (E : Mat N) (e : ℝ) where
  bits : Fin m → Mat N
  claim : Mat N
  bit_projection : ∀ i, Capacity.Edge.IsProjection (bits i)
  claim_projection : Capacity.Edge.IsProjection claim
  bit_commute : ∀ i j, Commute (bits i) (bits j)
  claim_commute : ∀ i, Commute claim (bits i)
  bit_close : ∀ i, ‖X i - bits i‖ ≤ repairFactor m * e
  claim_close : ‖E - claim‖ ≤ repairFactor m * e

private theorem round_bit (X : Mat N) (hX : Contraction X) {e : ℝ} (he : 0 ≤ e)
    (ht : ‖X - Xᵀ‖ ≤ e) (hi : ‖X - X * X‖ ≤ e) :
    ∃ B, Capacity.Edge.IsProjection B ∧ ‖X - B‖ ≤ 4 * e := by
  have hc := (MatrixCompress.contraction_iff X).mp hX
  have hct := (MatrixCompress.contraction_iff Xᵀ).mp hX.transpose
  have hl : (1 - Xᴴ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Dove.IsContraction] using hc
  have hr : (1 - X * Xᴴ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Dove.IsContraction] using hct
  obtain ⟨B, hB, hd⟩ := MatrixRound.exists_rounding_of_contraction X hl hr
  rw [conjTranspose_eq_transpose_of_trivial] at hd
  refine ⟨B, hB, ?_⟩
  rw [norm_sub_rev X B]
  linarith

private theorem product_change {A B A' B' : Mat N}
    (hA' : Contraction A') (hB : Contraction B) :
    ‖A' * B' - A * B‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
  rw [show A' * B' - A * B = (A' - A) * B + A' * (B' - B) by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (mul_right_le hB _) (mul_left_le hA' _))

/-- The locally tested projection and commutator rows give one family of
exact commuting projections, on the same level space. -/
theorem exists_rounded_bits_claim (X : Fin m → Mat N) (E : Mat N)
    (hX : ∀ i, Contraction (X i)) (hE : Capacity.Edge.IsProjection E)
    {e : ℝ} (he : 0 ≤ e)
    (ht : ∀ i, ‖X i - (X i)ᵀ‖ ≤ e) (hi : ∀ i, ‖X i - X i * X i‖ ≤ e)
    (hcomm : ∀ i j, ‖X i * X j - X j * X i‖ ≤ e)
    (hclaim : ∀ i, ‖E * X i - X i * E‖ ≤ e) : Nonempty (Rounded X E e) := by
  choose B hB hdist using fun i => round_bit (X i) (hX i) he (ht i) (hi i)
  let A : Fin (m + 1) → Mat N := Fin.cons E X
  let G : Fin (m + 1) → Mat N := Fin.cons E B
  have hAc (i : Fin (m + 1)) : Contraction (A i) :=
    Fin.cases (contraction_projection hE) hX i
  have hG (i : Fin (m + 1)) : Capacity.Edge.IsProjection (G i) := Fin.cases hE hB i
  have hGA (i : Fin (m + 1)) : ‖G i - A i‖ ≤ 4 * e := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [G, A, he]
    · simpa only [A, G, Fin.cons_succ, norm_sub_rev (B j) (X j)] using hdist j
  have hAcmm (i j : Fin (m + 1)) : ‖A i * A j - A j * A i‖ ≤ e := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [sub_self, norm_zero] using he
      · exact hclaim j
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [A, Fin.cons_succ, Fin.cons_zero, norm_sub_rev (X i * E) (E * X i)] using hclaim i
      · exact hcomm i j
  have hGcomm (i j : Fin (m + 1)) : ‖G i * G j - G j * G i‖ ≤ 17 * e := by
    let D := A i * A j - A j * A i
    have hu := product_change (contraction_projection (hG i)) (hAc j) (B' := G j) (A := A i)
    have hv := product_change (contraction_projection (hG j)) (hAc i) (B' := G i) (A := A j)
    have heq : G i * G j - G j * G i = D +
        ((G i * G j - A i * A j) - (G j * G i - A j * A i)) := by
      dsimp only [D]
      abel
    rw [heq]
    calc
      _ ≤ ‖D‖ + ‖(G i * G j - A i * A j) - (G j * G i - A j * A i)‖ := norm_add_le _ _
      _ ≤ e + (‖G i * G j - A i * A j‖ + ‖G j * G i - A j * A i‖) :=
        add_le_add (hAcmm i j) (norm_sub_le _ _)
      _ ≤ _ := by linarith [hGA i, hGA j]
  obtain ⟨C, hC, hcommC, hGC⟩ := SeedRepair.exists_commuting_projections G hG
    (17 * e) (by positivity) hGcomm
  have hAC (i : Fin (m + 1)) : ‖A i - C i‖ ≤ repairFactor m * e := by
    have hs : ‖A i - C i‖ ≤ ‖A i - G i‖ + ‖G i - C i‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (A i) (G i)] at hs
    refine hs.trans ((add_le_add (hGA i) (hGC i)).trans ?_)
    rw [repairFactor, Nat.cast_add, Nat.cast_one]
    ring_nf <;> rfl
  exact ⟨⟨fun i => C i.succ, C 0, fun i => hC i.succ, hC 0,
    fun i j => hcommC i.succ j.succ, fun i => hcommC 0 i.succ,
    fun i => hAC i.succ, hAC 0⟩⟩

namespace Rounded

variable {X : Fin m → Mat N} {E : Mat N} {e : ℝ}

/-- The joint bit eigenspaces, before restricting any of them to the claim. -/
def partition (r : Rounded X E e) : Partition (Fin m → Bool) (Fin N) :=
  joint r.bits r.bit_projection (fun i j => (r.bit_commute i j).eq)

@[simp] theorem partition_unit (r : Rounded X E e) : r.partition.unit = 1 :=
  joint_unit _ _ _

theorem bit_partition (r : Rounded X E e) (i : Fin m) (u : Fin m → Bool) :
    r.bits i * r.partition.proj u = bitScalar (u i) • r.partition.proj u :=
  mul_joint_proj _ _ _ _ _

theorem claim_partition (r : Rounded X E e) (u : Fin m → Bool) :
    Commute r.claim (r.partition.proj u) := joint_proj_commute _ _ _ r.claim_commute u

/-- The trace of a repaired bit is the mass of words with that bit set. -/
theorem bit_marginal (r : Rounded X E e) (i : Fin m) :
    (r.bits i).trace = ∑ u, bitScalar (u i) * (r.partition.proj u).trace := by
  calc
    _ = (r.bits i * r.partition.unit).trace := by rw [partition_unit, mul_one]
    _ = _ := by
      simp only [Partition.unit, Partition.select, Matrix.mul_sum, trace_sum, bit_partition,
        trace_smul, smul_eq_mul]

/-- A printed last-bit target and its repaired bit are both projections.
Their trace error is therefore quadratic in the local row budget. -/
theorem bit_trace_error (r : Rounded X E e) (i : Fin m) (T : Mat N)
    (hT : Capacity.Edge.IsProjection T) (hr : ‖T - X i‖ ≤ e) :
    |T.trace - (r.bits i).trace| ≤ ((1 + repairFactor m) * e) ^ 2 := by
  have hnorm : ‖T - r.bits i‖ ≤ (1 + repairFactor m) * e := by
    calc
      _ ≤ ‖T - X i‖ + ‖X i - r.bits i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e + repairFactor m * e := add_le_add hr (r.bit_close i)
      _ = _ := by ring
  exact (MatrixRound.abs_trace_sub_le_frobenius_sq T (r.bits i) hT (r.bit_projection i)).trans
    ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).mpr hnorm)

/-- Quadratic trace control for any nonnegative finite weighting of
prescribed target bits, including the binary weights of a last digit. -/
theorem weighted_trace_error (r : Rounded X E e) {I : Type} [Fintype I]
    (index : I → Fin m) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (T : I → Mat N) (hT : ∀ i, Capacity.Edge.IsProjection (T i))
    (hr : ∀ i, ‖T i - X (index i)‖ ≤ e) :
    |(∑ i, w i * (T i).trace) - ∑ i, w i * (r.bits (index i)).trace| ≤
      (∑ i, w i) * ((1 + repairFactor m) * e) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (r.bit_trace_error (index i) (T i) (hT i) (hr i)) (hw i)

end Rounded

end Networks.MatrixRepair

#print axioms Networks.MatrixRepair.exists_rounded_bits_claim
#print axioms Networks.MatrixRepair.Rounded.bit_marginal
#print axioms Networks.MatrixRepair.Rounded.weighted_trace_error
