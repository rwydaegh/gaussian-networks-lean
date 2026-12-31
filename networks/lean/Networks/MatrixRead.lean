import Networks.MatrixReadSyntax
import Networks.Gram
import Capacity.Edges
import Capacity.Tangent

/-! Read back a finite sequence of compressed register updates at its receiving level. -/

namespace Networks.MatrixRead

noncomputable section

open Matrix

variable {N : ℕ}

section OperatorNorm
open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm, written explicitly when working with two norms. -/
def op (A : Mat N) : ℝ := ‖A‖

theorem op_nonneg (A : Mat N) : 0 ≤ op A := norm_nonneg _

@[simp] theorem op_zero : op (0 : Mat N) = 0 := norm_zero

@[simp] theorem op_adjoint (A : Mat N) : op Aᴴ = op A := l2_opNorm_conjTranspose A

theorem op_mul_le (A B : Mat N) : op (A * B) ≤ op A * op B := l2_opNorm_mul A B

theorem op_add_le (A B : Mat N) : op (A + B) ≤ op A + op B := norm_add_le A B

theorem op_sub_le (A B : Mat N) : op (A - B) ≤ op A + op B := norm_sub_le A B

theorem op_smul_le (c : ℝ) (A : Mat N) : op (c • A) ≤ |c| * op A := by
  simpa only [op, Real.norm_eq_abs] using norm_smul_le c A

theorem op_projection_le {P : Mat N} (hP : Capacity.Edge.IsProjection P) : op P ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  have hstar : Pᴴ = P := by simpa using hP.1
  rw [hstar, hP.2] at h
  change op P = op P * op P at h
  by_contra! hgt
  nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < op P by linarith)]

end OperatorNorm

open scoped Matrix.Norms.Frobenius

theorem mul_left_le (A F : Mat N) : ‖A * F‖ ≤ op A * ‖F‖ := by
  have h := Capacity.Tangent.frob_mul_le A F
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (op_nonneg A) (norm_nonneg F))).mp
  simpa only [Capacity.Tangent.frobSq, ← conjTranspose_eq_transpose_of_trivial,
    ← Networks.Gram.frobenius_sq_eq_trace, mul_pow, op] using h

theorem mul_right_le (F A : Mat N) : ‖F * A‖ ≤ op A * ‖F‖ := by
  simpa only [conjTranspose_mul, op_adjoint, frobenius_norm_conjTranspose] using
    (calc
      ‖F * A‖ = ‖(F * A)ᴴ‖ := (frobenius_norm_conjTranspose _).symm
      _ = ‖Aᴴ * Fᴴ‖ := by rw [conjTranspose_mul]
      _ ≤ op Aᴴ * ‖Fᴴ‖ := mul_left_le _ _)

theorem mul_left_contraction {A : Mat N} (hA : op A ≤ 1) (F : Mat N) :
    ‖A * F‖ ≤ ‖F‖ :=
  (mul_left_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

theorem mul_right_contraction {A : Mat N} (hA : op A ≤ 1) (F : Mat N) :
    ‖F * A‖ ≤ ‖F‖ :=
  (mul_right_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

/-- Remove a right-hand transport using only the coisometry defect. -/
theorem remove_link {F P W : Mat N} (hF : F * P = F) (hW : op W ≤ 1) :
    ‖F‖ ≤ ‖F * W‖ + op F * ‖W * Wᴴ - P‖ := by
  have he : F = (F * W) * Wᴴ - F * (W * Wᴴ - P) := by
    rw [mul_sub, Matrix.mul_assoc, hF]
    abel
  calc
    ‖F‖ ≤ ‖(F * W) * Wᴴ‖ + ‖F * (W * Wᴴ - P)‖ := by
      conv_lhs => rw [he]
      exact norm_sub_le _ _
    _ ≤ _ := add_le_add (mul_right_contraction (by rw [op_adjoint]; exact hW) _) (mul_left_le _ _)

/-- At the entering reset, the two update rows give the initial register
bounds in the receiving corner. -/
theorem reset_error {P W Z Y : Mat N} {e : ℝ} (hP : Capacity.Edge.IsProjection P)
    (hW : op W ≤ 1) (hPW : P * W = W) (hZP : Z * P = Z) (hYP : Y * P = Y)
    (hZ : op Z ≤ 1) (hY : op Y ≤ 1) (hco : ‖W * Wᴴ - P‖ ≤ e)
    (hz : ‖Z * W - W‖ ≤ e) (hy : ‖Y * W‖ ≤ e) :
    ‖P - Z‖ ≤ 3 * e ∧ ‖Y‖ ≤ 2 * e := by
  have he := (norm_nonneg _).trans hco
  have hF : (P - Z) * P = P - Z := by rw [sub_mul, hP.2, hZP]
  have hf : op (P - Z) ≤ 2 := (op_sub_le _ _).trans (by linarith [op_projection_le hP])
  have hnorm : ‖(P - Z) * W‖ ≤ e := by
    rw [sub_mul, hPW, norm_sub_rev]
    exact hz
  have h₁ := (remove_link hF hW).trans (add_le_add hnorm
    (mul_le_mul hf hco (norm_nonneg _) (by norm_num)))
  have h₂ := (remove_link hYP hW).trans (add_le_add hy
    (mul_le_mul hY hco (norm_nonneg _) zero_le_one))
  exact ⟨by linarith, by linarith⟩

/-- Data on the levels of one stage, beginning immediately after its start tick.
The final level is `K`. All error bounds use one unnormalized Frobenius norm. -/
structure Stage (N K : ℕ) (e : ℝ) where
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  weight_le_one : weight ≤ 1
  P : ℕ → Mat N
  W : ℕ → Mat N
  X : ℕ → Letter → Mat N
  Z : ℕ → Mat N
  Y : ℕ → Mat N
  tick : ℕ → Tick
  projection : ∀ i, Capacity.Edge.IsProjection (P i)
  link_left : ∀ i, P (i + 1) * W i = W i
  link_right : ∀ i, W i * P i = W i
  link_contract : ∀ i, op (W i) ≤ 1
  letter_left : ∀ i a, P i * X i a = X i a
  letter_right : ∀ i a, X i a * P i = X i a
  letter_contract : ∀ i a, op (X i a) ≤ 1
  z_right : ∀ i, Z i * P i = Z i
  y_right : ∀ i, Y i * P i = Y i
  z_contract : ∀ i, op (Z i) ≤ 1
  y_contract : ∀ i, op (Y i) ≤ 1
  coisometry : ∀ i < K, ‖W i * (W i)ᴴ - P (i + 1)‖ ≤ e
  hold : ∀ i < K, ∀ a, ‖X (i + 1) a * W i - W i * X i a‖ ≤ e
  z_init : ‖P 0 - Z 0‖ ≤ e
  y_init : ‖Y 0‖ ≤ e
  z_update : ∀ i < K,
    ‖Z (i + 1) * W i - W i * (tick i).nextZ (P i) (X i) (Z i)‖ ≤ e
  y_update : ∀ i < K,
    ‖Y (i + 1) * W i - W i * (tick i).nextYWith weight (Z i) (Y i)‖ ≤ e
  test : ∀ i < K, tick i = .test → ‖Y i‖ ≤ e

namespace Stage

variable {K : ℕ} {e : ℝ} (s : Stage N K e)

include s in
private theorem error_nonneg : 0 ≤ e := (norm_nonneg _).trans s.z_init

private def transportFrom (P : Mat N) (W : ℕ → Mat N) (i : ℕ) : ℕ → Mat N
  | 0 => P
  | d + 1 => transportFrom P W (i + 1) d * W i

/-- The product of links from level `i` to the final corner. -/
def transport (i : ℕ) : Mat N := transportFrom (s.P K) s.W i (K - i)

@[simp] theorem transport_last : s.transport K = s.P K := by simp [transport, transportFrom]

theorem transport_step {i : ℕ} (hi : i < K) :
    s.transport i = s.transport (i + 1) * s.W i := by
  have hd : K - i = K - (i + 1) + 1 := by omega
  conv_lhs => rw [transport, hd, transportFrom]
  rfl

private theorem induction_to_last {p : ℕ → Prop} (hK : p K)
    (hstep : ∀ i < K, p (i + 1) → p i) {i : ℕ} (hi : i ≤ K) : p i := by
  have aux (d j : ℕ) (hj : j + d = K) : p j := by
    induction d generalizing j with
    | zero => rw [show j = K by omega]; exact hK
    | succ d ih => exact hstep j (by omega) (ih (j + 1) (by omega))
  exact aux (K - i) i (by omega)

theorem transport_right {i : ℕ} (hi : i ≤ K) : s.transport i * s.P i = s.transport i := by
  apply induction_to_last (K := K) _ _ hi
  · rw [s.transport_last, (s.projection K).2]
  · intro j hj _
    rw [s.transport_step hj, Matrix.mul_assoc, s.link_right]

theorem transport_left {i : ℕ} (hi : i ≤ K) : s.P K * s.transport i = s.transport i := by
  apply induction_to_last (K := K) _ _ hi
  · rw [s.transport_last, (s.projection K).2]
  · intro j hj ih
    rw [s.transport_step hj, ← Matrix.mul_assoc, ih]

theorem transport_contract {i : ℕ} (hi : i ≤ K) : op (s.transport i) ≤ 1 := by
  apply induction_to_last (K := K) _ _ hi
  · simpa only [s.transport_last] using op_projection_le (s.projection K)
  · intro j hj ih
    rw [s.transport_step hj]
    exact (op_mul_le _ _).trans ((mul_le_of_le_one_left (op_nonneg _) ih).trans (s.link_contract j))

theorem transport_coisometry {i : ℕ} (hi : i ≤ K) :
    ‖s.transport i * (s.transport i)ᴴ - s.P K‖ ≤ ((K - i : ℕ) : ℝ) * e := by
  apply induction_to_last (K := K) _ _ hi
  · simp [conjTranspose_eq_transpose_of_trivial, (s.projection K).1, (s.projection K).2]
  · intro j hj ih
    let T := s.transport (j + 1)
    have hT := s.transport_contract (show j + 1 ≤ K by omega)
    have hTP : T * s.P (j + 1) = T := s.transport_right (by omega)
    have hsplit : s.transport j * (s.transport j)ᴴ - s.P K =
        T * (s.W j * (s.W j)ᴴ - s.P (j + 1)) * Tᴴ + (T * Tᴴ - s.P K) := by
      rw [s.transport_step hj, conjTranspose_mul, mul_sub, sub_mul, hTP]
      simp only [T, Matrix.mul_assoc]
      abel
    have hd : K - j = K - (j + 1) + 1 := by omega
    calc
      _ ≤ ‖T * (s.W j * (s.W j)ᴴ - s.P (j + 1)) * Tᴴ‖ + ‖T * Tᴴ - s.P K‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ e + ((K - (j + 1) : ℕ) : ℝ) * e := add_le_add
        ((mul_right_contraction (by rw [op_adjoint]; exact hT) _).trans
          ((mul_left_contraction hT _).trans (s.coisometry j hj))) ih
      _ = _ := by rw [hd, Nat.cast_add, Nat.cast_one]; ring

theorem transport_hold {i : ℕ} (hi : i ≤ K) (a : Letter) :
    ‖s.X K a * s.transport i - s.transport i * s.X i a‖ ≤ ((K - i : ℕ) : ℝ) * e := by
  apply induction_to_last (K := K) _ _ hi
  · simp [s.letter_left, s.letter_right]
  · intro j hj ih
    let T := s.transport (j + 1)
    have hT := s.transport_contract (show j + 1 ≤ K by omega)
    have hsplit : s.X K a * s.transport j - s.transport j * s.X j a =
        (s.X K a * T - T * s.X (j + 1) a) * s.W j +
          T * (s.X (j + 1) a * s.W j - s.W j * s.X j a) := by
      rw [s.transport_step hj]
      dsimp [T]
      noncomm_ring
    have hd : K - j = K - (j + 1) + 1 := by omega
    calc
      _ ≤ ‖(s.X K a * T - T * s.X (j + 1) a) * s.W j‖ +
          ‖T * (s.X (j + 1) a * s.W j - s.W j * s.X j a)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ((K - (j + 1) : ℕ) : ℝ) * e + e := add_le_add
        ((mul_right_contraction (s.link_contract j) _).trans ih)
        ((mul_left_contraction hT _).trans (s.hold j hj a))
      _ = _ := by rw [hd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The intended monomial evaluated in the final corner. -/
abbrev z (i : ℕ) : Mat N := (runWith s.weight (s.P K) (s.X K) s.tick i).1

/-- The intended row sum evaluated in the final corner. -/
abbrev y (i : ℕ) : Mat N := (runWith s.weight (s.P K) (s.X K) s.tick i).2

private theorem z_succ (i : ℕ) : s.z (i + 1) = (s.tick i).nextZ (s.P K) (s.X K) (s.z i) := rfl

private theorem y_succ (i : ℕ) : s.y (i + 1) = (s.tick i).nextYWith s.weight (s.z i) (s.y i) := rfl

private theorem abs_coeff (negative : Bool) : |Tick.coeff s.weight negative| ≤ 1 := by
  cases negative <;> simpa [Tick.coeff, abs_of_nonneg s.weight_nonneg] using s.weight_le_one

private theorem term_contract (negative : Bool) (A : Mat N) :
    op (Tick.coeff s.weight negative • A) ≤ op A :=
  (op_smul_le _ _).trans (mul_le_of_le_one_left (op_nonneg _) (s.abs_coeff negative))

private theorem run_op_bounds (i : ℕ) : op (s.z i) ≤ 1 ∧ op (s.y i) ≤ (i : ℝ) := by
  induction i with
  | zero =>
    simp only [z, y, runWith_zero, op_zero, Nat.cast_zero, le_refl, and_true]
    exact op_projection_le (s.projection K)
  | succ i ih =>
    have hp := op_projection_le (s.projection K)
    have hy : op (s.y i) ≤ (i : ℝ) + 1 := ih.2.trans (by linarith)
    rw [z_succ, y_succ, Nat.cast_succ]
    cases s.tick i with
    | start | test =>
      exact ⟨hp, by simp only [Tick.nextYWith, op_zero]; positivity⟩
    | idle | reward => exact ⟨ih.1, hy⟩
    | mul a =>
      refine ⟨(op_mul_le _ _).trans ?_, hy⟩
      exact (mul_le_of_le_one_left (op_nonneg _) (s.letter_contract K a)).trans ih.1
    | add negative =>
      exact ⟨hp, (op_add_le _ _).trans (add_le_add ih.2
        ((s.term_contract negative _).trans ih.1))⟩

private theorem run_right (i : ℕ) : s.z i * s.P K = s.z i ∧ s.y i * s.P K = s.y i := by
  induction i with
  | zero => exact ⟨(s.projection K).2, zero_mul _⟩
  | succ i ih =>
    rw [z_succ, y_succ]
    cases s.tick i with
    | start | test => exact ⟨(s.projection K).2, zero_mul _⟩
    | idle | reward => exact ih
    | mul a => exact ⟨by simp only [Tick.nextZ, Matrix.mul_assoc, ih.1], ih.2⟩
    | add negative => exact ⟨(s.projection K).2,
        by simp only [Tick.nextYWith, add_mul, smul_mul_assoc, ih.1, ih.2]⟩

private def discrepancy (i : ℕ) (A U : Mat N) : ℝ :=
  ‖A * s.transport i - s.transport i * U‖

private theorem discrepancy_nonneg (i : ℕ) (A U : Mat N) : 0 ≤ s.discrepancy i A U :=
  norm_nonneg _

set_option maxHeartbeats 800000 in
private theorem advance {i : ℕ} (hi : i < K) (A B U : Mat N) {cap : ℝ}
    (hA : op A ≤ cap) (hB : op B ≤ 1) (hBP : B * s.P (i + 1) = B)
    (hupdate : ‖B * s.W i - s.W i * U‖ ≤ e) :
    s.discrepancy (i + 1) A B ≤ s.discrepancy i A U + (cap + 2) * e := by
  let T := s.transport (i + 1)
  let F := A * T - T * B
  have hT := s.transport_contract (show i + 1 ≤ K by omega)
  have hTP : T * s.P (i + 1) = T := s.transport_right (by omega)
  have hF : F * s.P (i + 1) = F := by
    simp only [F, sub_mul, Matrix.mul_assoc, hTP, hBP]
  have hop : op F ≤ cap + 1 := by
    refine (op_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (op_mul_le _ _).trans ((mul_le_of_le_one_right (op_nonneg _) hT).trans hA)
    · exact (op_mul_le _ _).trans ((mul_le_of_le_one_left (op_nonneg _) hT).trans hB)
  have hsplit : F * s.W i = (A * s.transport i - s.transport i * U) -
      T * (B * s.W i - s.W i * U) := by
    rw [s.transport_step hi]
    dsimp [F, T]
    noncomm_ring
  have hmul : ‖F * s.W i‖ ≤ s.discrepancy i A U + e := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add_right ((mul_left_contraction hT _).trans hupdate) _)
  calc
    _ = ‖F‖ := rfl
    _ ≤ ‖F * s.W i‖ + op F * ‖s.W i * (s.W i)ᴴ - s.P (i + 1)‖ :=
      remove_link hF (s.link_contract i)
    _ ≤ (s.discrepancy i A U + e) + (cap + 1) * e :=
      add_le_add hmul (mul_le_mul hop (s.coisometry i hi) (norm_nonneg _)
        ((op_nonneg _).trans hop))
    _ = _ := by ring

private theorem reset_discrepancy {i : ℕ} (hi : i ≤ K) :
    s.discrepancy i (s.P K) (s.P i) = 0 := by
  rw [discrepancy, s.transport_left hi, s.transport_right hi, sub_self, norm_zero]

private theorem mul_discrepancy {i : ℕ} (hi : i ≤ K) (a : Letter) :
    s.discrepancy i (s.X K a * s.z i) (s.X i a * s.Z i) ≤
      s.discrepancy i (s.z i) (s.Z i) + (K : ℝ) * e := by
  let T := s.transport i
  have hsplit : (s.X K a * s.z i) * T - T * (s.X i a * s.Z i) =
      s.X K a * (s.z i * T - T * s.Z i) + (s.X K a * T - T * s.X i a) * s.Z i := by
    noncomm_ring
  have hcast : ((K - i : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K i
  unfold discrepancy
  change ‖(s.X K a * s.z i) * T - T * (s.X i a * s.Z i)‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add (mul_left_contraction (s.letter_contract K a) _) ?_)
  exact (mul_right_contraction (s.z_contract i) _).trans
    ((s.transport_hold hi a).trans (mul_le_mul_of_nonneg_right hcast s.error_nonneg))

set_option maxHeartbeats 800000 in
private theorem add_discrepancy (i : ℕ) (negative : Bool) :
    s.discrepancy i (s.y i + Tick.coeff s.weight negative • s.z i)
      (s.Y i + Tick.coeff s.weight negative • s.Z i) ≤
        s.discrepancy i (s.y i) (s.Y i) + s.discrepancy i (s.z i) (s.Z i) := by
  let c := Tick.coeff s.weight negative
  let T := s.transport i
  have hsplit : (s.y i + c • s.z i) * T - T * (s.Y i + c • s.Z i) =
      (s.y i * T - T * s.Y i) + c • (s.z i * T - T * s.Z i) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  unfold discrepancy
  change ‖(s.y i + c • s.z i) * T - T * (s.Y i + c • s.Z i)‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (s.abs_coeff negative)

private def stepCost (K : ℕ) (e : ℝ) : ℝ := (2 * (K : ℝ) + 3) * e

include s in
private theorem stepCost_nonneg : 0 ≤ stepCost K e := by
  have := s.error_nonneg
  unfold stepCost
  positivity

set_option maxHeartbeats 800000 in
private theorem z_step {i : ℕ} (hi : i < K) :
    s.discrepancy (i + 1) (s.z (i + 1)) (s.Z (i + 1)) ≤
      s.discrepancy i (s.z i) (s.Z i) + stepCost K e := by
  have hu := s.advance hi (s.z (i + 1)) (s.Z (i + 1)) _ (s.run_op_bounds (i + 1)).1
    (s.z_contract _) (s.z_right _) (s.z_update i hi)
  have he := s.error_nonneg
  have hk : (0 : ℝ) ≤ K := by positivity
  rw [z_succ] at hu ⊢
  have h := s.discrepancy_nonneg i (s.z i) (s.Z i)
  have hrest : (1 + 2) * e ≤ stepCost K e := by unfold stepCost; nlinarith
  cases ht : s.tick i with
  | start | add _ | test =>
    simp only [ht, Tick.nextZ, s.reset_discrepancy hi.le, zero_add] at hu ⊢
    linarith
  | idle | reward =>
    simp only [ht, Tick.nextZ] at hu ⊢
    linarith
  | mul a =>
    simp only [ht, Tick.nextZ] at hu ⊢
    have hm := s.mul_discrepancy hi.le a
    unfold stepCost
    nlinarith only [hu, hm, mul_nonneg hk he]

set_option maxHeartbeats 800000 in
private theorem y_step {i : ℕ} (hi : i < K) :
    s.discrepancy (i + 1) (s.y (i + 1)) (s.Y (i + 1)) ≤
      s.discrepancy i (s.y i) (s.Y i) + s.discrepancy i (s.z i) (s.Z i) + stepCost K e := by
  have hcast : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (show i + 1 ≤ K by omega)
  have hcap := (s.run_op_bounds (i + 1)).2.trans hcast
  have hu := s.advance hi (s.y (i + 1)) (s.Y (i + 1)) _ hcap
    (s.y_contract _) (s.y_right _) (s.y_update i hi)
  have he := s.error_nonneg
  have hk : (0 : ℝ) ≤ K := by positivity
  have hy := s.discrepancy_nonneg i (s.y i) (s.Y i)
  have hz := s.discrepancy_nonneg i (s.z i) (s.Z i)
  have hrest : ((K : ℝ) + 2) * e ≤ stepCost K e := by unfold stepCost; nlinarith
  rw [y_succ] at hu ⊢
  cases ht : s.tick i with
  | start | test =>
    simp only [ht, Tick.nextYWith, discrepancy, zero_mul, mul_zero, sub_self, norm_zero,
      zero_add] at hu ⊢
    unfold discrepancy at hy hz
    linarith
  | idle | mul _ | reward =>
    simp only [ht, Tick.nextYWith] at hu ⊢
    linarith
  | add negative =>
    simp only [ht, Tick.nextYWith] at hu ⊢
    have hadd := s.add_discrepancy i negative
    linarith

set_option maxHeartbeats 1000000 in
private theorem discrepancy_bounds (i : ℕ) (hi : i ≤ K) :
    s.discrepancy i (s.z i) (s.Z i) ≤ ((i : ℝ) + 1) * stepCost K e ∧
    s.discrepancy i (s.y i) (s.Y i) ≤ ((i : ℝ) + 1) ^ 2 * stepCost K e := by
  have he := s.error_nonneg
  have hk : (0 : ℝ) ≤ K := by positivity
  have hd := s.stepCost_nonneg
  induction i with
  | zero =>
    have hT := s.transport_contract (show 0 ≤ K by omega)
    have hsplit : s.P K * s.transport 0 - s.transport 0 * s.Z 0 =
        s.transport 0 * (s.P 0 - s.Z 0) := by
      rw [mul_sub, s.transport_left (by omega), s.transport_right (by omega)]
    have hz : s.discrepancy 0 (s.z 0) (s.Z 0) ≤ e := by
      unfold discrepancy
      change ‖s.P K * s.transport 0 - s.transport 0 * s.Z 0‖ ≤ e
      rw [hsplit]
      exact (mul_left_contraction hT _).trans s.z_init
    have hy : s.discrepancy 0 (s.y 0) (s.Y 0) ≤ e := by
      unfold discrepancy
      change ‖0 * s.transport 0 - s.transport 0 * s.Y 0‖ ≤ e
      rw [zero_mul, zero_sub, norm_neg]
      exact (mul_left_contraction hT _).trans s.y_init
    simp only [Nat.cast_zero, zero_add, one_pow, one_mul]
    have hbase : e ≤ stepCost K e := by unfold stepCost; nlinarith
    exact ⟨hz.trans hbase, hy.trans hbase⟩
  | succ i ih =>
    have hil : i < K := by omega
    obtain ⟨hz, hy⟩ := ih hil.le
    have hzs := s.z_step hil
    have hys := s.y_step hil
    rw [Nat.cast_succ]
    constructor
    · linarith
    · have hscalar : ((i : ℝ) + 1) ^ 2 + ((i : ℝ) + 1) + 1 ≤ ((i : ℝ) + 1 + 1) ^ 2 := by
        have hi' : (0 : ℝ) ≤ i := by positivity
        linarith
      calc
        _ ≤ ((i : ℝ) + 1) ^ 2 * stepCost K e + ((i : ℝ) + 1) * stepCost K e +
            stepCost K e := hys.trans (add_le_add_left (add_le_add hy hz) _)
        _ = (((i : ℝ) + 1) ^ 2 + ((i : ℝ) + 1) + 1) * stepCost K e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hd

set_option maxHeartbeats 1000000 in
/-- At each test, read the intended scaled row in the final corner. The same
bound works for every weight between zero and one and every test in the stage. -/
theorem test_error {i : ℕ} (hi : i < K) (ht : s.tick i = .test) :
    ‖s.y i‖ ≤ 6 * ((K : ℝ) + 1) ^ 3 * e := by
  let T := s.transport i
  have hT := s.transport_contract hi.le
  have he := s.error_nonneg
  have hk : (0 : ℝ) ≤ K := by positivity
  have hcast : (i : ℝ) ≤ K := by exact_mod_cast hi.le
  have hdcast : ((K - i : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K i
  have hco := (s.transport_coisometry hi.le).trans (mul_le_mul_of_nonneg_right hdcast he)
  have hY := (mul_left_contraction hT (s.Y i)).trans (s.test i hi ht)
  have hprev : s.discrepancy i (s.y i) (s.Y i) ≤ ((K : ℝ) + 1) ^ 2 * stepCost K e :=
    (s.discrepancy_bounds i hi.le).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hcast 1) 2) s.stepCost_nonneg)
  have hsum : ‖s.y i * T‖ ≤ s.discrepancy i (s.y i) (s.Y i) + ‖T * s.Y i‖ := by
    have hsplit : s.y i * T = (s.y i * T - T * s.Y i) + T * s.Y i := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  calc
    ‖s.y i‖ ≤ ‖s.y i * T‖ + op (s.y i) * ‖T * Tᴴ - s.P K‖ :=
      remove_link (s.run_right i).2 hT
    _ ≤ (((K : ℝ) + 1) ^ 2 * stepCost K e + e) + (K : ℝ) * ((K : ℝ) * e) :=
      add_le_add (hsum.trans (add_le_add hprev hY))
        (mul_le_mul ((s.run_op_bounds i).2.trans hcast) hco (norm_nonneg _) hk)
    _ ≤ _ := by
      have hpoly : ((K : ℝ) + 1) ^ 2 * (2 * (K : ℝ) + 3) + 1 + (K : ℝ) ^ 2 ≤
          6 * ((K : ℝ) + 1) ^ 3 := by
        have hsq : 0 ≤ (K : ℝ) ^ 2 := sq_nonneg _
        have hcu : 0 ≤ (K : ℝ) ^ 3 := by positivity
        linarith only [hk, hsq, hcu]
      unfold stepCost
      nlinarith only [mul_le_mul_of_nonneg_right hpoly he]

/-- Recover a bound on the unscaled polynomial row from its intended weighted value. -/
theorem test_row_error {i : ℕ} (hi : i < K) (ht : s.tick i = .test)
    (hw : 0 < s.weight) {row : Mat N} (hrow : s.y i = s.weight • row) :
    ‖row‖ ≤ 6 * ((K : ℝ) + 1) ^ 3 * e / s.weight := by
  have h := s.test_error hi ht
  rw [hrow, norm_smul, Real.norm_eq_abs, abs_of_pos hw, mul_comm s.weight] at h
  exact (le_div_iff₀ hw).2 h

end Stage
end
end Networks.MatrixRead

#print axioms Networks.MatrixRead.Stage.test_error
#print axioms Networks.MatrixRead.Stage.test_row_error
#print axioms Networks.MatrixRead.reset_error
