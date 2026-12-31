import Networks.Degree

/-!
Scalar payment for the packed controller. The schedule specifies receiving levels
and the number of slots in each stage. The rank estimates used here are premises
about normalized traces.
-/

namespace Networks.Register

open Capacity Filter
open scoped BigOperators Topology Classical

/-- Receiving levels are positive and strictly increasing. Slot counts are
positive and nondecreasing. Both sequences can be computed without the halting bits. -/
structure Schedule where
  level : ℕ → ℕ
  slots : ℕ → ℕ
  level_comp : Computable level
  slots_comp : Computable slots
  level_pos : ∀ j, 0 < level j
  level_strict : StrictMono level
  slots_pos : ∀ j, 0 < slots j
  slots_mono : Monotone slots

namespace Schedule

variable (q : Schedule)

def denominator (S j : ℕ) : ℕ :=
  2 ^ (q.level j + 2) * S ^ q.level j * q.slots j

/-- The rational code for the discounted fraction of a level occupied by one slot. -/
def weight (S j : ℕ) : QCode :=
  (1, 0, q.denominator S j - 1)

private theorem power_comp (b : ℕ) : Computable (fun n : ℕ => b ^ n) := by
  let f (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x * b) n
  have hf : Computable f :=
    Computable.nat_rec (h := fun _ p => p.2 * b) Computable.id (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.const b)).to₂
  apply hf.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n * b = b ^ (n + 1)
    rw [ih, pow_succ]

theorem weight_comp (S : ℕ) : Computable (q.weight S) := by
  have hl := q.level_comp
  have hplus := Primrec.nat_add.to_comp.comp hl (Computable.const 2)
  have hd : Computable (q.denominator S) :=
    Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp
      ((power_comp 2).comp hplus) ((power_comp S).comp hl)) q.slots_comp
  exact (Computable.const 1).pair ((Computable.const 0).pair
    (Primrec.nat_sub.to_comp.comp hd (Computable.const 1)))

private theorem denominator_pos {S : ℕ} (hS : 0 < S) (j : ℕ) :
    0 < q.denominator S j := by
  have := q.slots_pos j
  unfold denominator
  positivity

theorem weight_val {S : ℕ} (hS : 0 < S) (j : ℕ) :
    (q.weight S j).val = 1 / (q.denominator S j : ℚ) := by
  simp only [weight, QCode.val, Nat.cast_one, Nat.cast_zero, sub_zero, ← Nat.cast_add_one,
    Nat.sub_add_cancel (q.denominator_pos hS j)]

theorem weight_pos {S : ℕ} (hS : 0 < S) (j : ℕ) :
    0 < (q.weight S j).val := by
  rw [q.weight_val hS]
  exact one_div_pos.mpr (by exact_mod_cast q.denominator_pos hS j)

theorem weight_step {S : ℕ} (hS : 0 < S) (j : ℕ) :
    (q.weight S (j + 1)).val ≤ (q.weight S j).val / (2 * S) := by
  have hk : q.level j + 1 ≤ q.level (j + 1) := q.level_strict (Nat.lt_succ_self j)
  have hm := q.slots_mono (Nat.le_succ j)
  have hd : 2 * S * q.denominator S j ≤ q.denominator S (j + 1) := by
    calc
      _ = 2 ^ (q.level j + 1 + 2) * S ^ (q.level j + 1) * q.slots j := by
        unfold denominator
        rw [show q.level j + 1 + 2 = (q.level j + 2) + 1 by omega, pow_succ, pow_succ S]
        ring
      _ ≤ _ := by
        unfold denominator
        gcongr
  rw [q.weight_val hS, q.weight_val hS, div_div]
  have hp : 0 < q.denominator S j * (2 * S) :=
    Nat.mul_pos (q.denominator_pos hS j) (Nat.mul_pos (by decide) hS)
  have hd' : q.denominator S j * (2 * S) ≤ q.denominator S (j + 1) := by
    simpa [mul_comm] using hd
  exact one_div_le_one_div_of_le (by exact_mod_cast hp) (by exact_mod_cast hd')

theorem weight_sep {S : ℕ} (hS : 4 ≤ S) (j : ℕ) :
    (q.weight S (j + 1)).val ≤ (q.weight S j).val / 4 := by
  have hS' : 0 < S := by omega
  refine (q.weight_step hS' j).trans ?_
  have hSQ : (4 : ℚ) ≤ S := by exact_mod_cast hS
  have := q.weight_pos hS' j
  gcongr
  linarith

/-- The exact trace fraction of level l. -/
def levelTrace (l : ℕ) : ℚ :=
  1 / 2 ^ (l + 2)

theorem weight_val_real {S : ℕ} (hS : 0 < S) (j : ℕ) :
    ((q.weight S j).val : ℝ) =
      (S : ℝ)⁻¹ ^ q.level j * (levelTrace (q.level j) : ℝ) / q.slots j := by
  rw [q.weight_val hS]
  push_cast [levelTrace, denominator]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
  ring

/-- The cap before discounting, extended by zero at levels without a reward. -/
noncomputable def reward (P : ℕ → Prop) : ℕ → ℝ :=
  Function.extend q.level (fun j => if P j then
    (levelTrace (q.level j) : ℝ) / q.slots j else 0) 0

theorem reward_at (P : ℕ → Prop) (j : ℕ) :
    q.reward P (q.level j) = if P j then (levelTrace (q.level j) : ℝ) / q.slots j else 0 :=
  q.level_strict.injective.extend_apply _ _ _

theorem reward_off (P : ℕ → Prop) {l : ℕ} (hl : l ∉ Set.range q.level) :
    q.reward P l = 0 :=
  Function.extend_apply' _ _ l hl

theorem reward_nonneg (P : ℕ → Prop) (l : ℕ) : 0 ≤ q.reward P l := by
  by_cases h : l ∈ Set.range q.level
  · obtain ⟨j, rfl⟩ := h
    rw [q.reward_at]
    split
    · unfold levelTrace
      positivity
    · exact le_rfl
  · rw [q.reward_off P h]

/-- Discounting the reward at the receiving levels gives precisely the digit sum. -/
theorem hasSum_discounted_reward (P : ℕ → Prop) {S : ℕ} (hS : 4 ≤ S) :
    HasSum (fun l : ℕ => (S : ℝ)⁻¹ ^ (l + 1) * q.reward P (l + 1))
      (digitSum (q.weight S) P) := by
  let recv (j : ℕ) := q.level j - 1
  have hrecv (j : ℕ) : recv j + 1 = q.level j :=
    Nat.sub_add_cancel (q.level_pos j)
  have hinj : Function.Injective recv := fun i j h =>
    q.level_strict.injective ((hrecv i).symm.trans ((congrArg (· + 1) h).trans (hrecv j)))
  have he : Function.extend recv (digit (q.weight S) P) 0 =
      (fun l : ℕ => (S : ℝ)⁻¹ ^ (l + 1) * q.reward P (l + 1)) := by
    funext l
    by_cases h : l ∈ Set.range recv
    · obtain ⟨j, rfl⟩ := h
      rw [hinj.extend_apply, hrecv, q.reward_at, digit, q.weight_val_real (by omega : 0 < S)]
      split <;> simp [mul_div_assoc]
    · have h' : l + 1 ∉ Set.range q.level := by
        rintro ⟨j, hj⟩
        exact h ⟨j, Nat.add_right_cancel ((hrecv j).trans hj)⟩
      rw [Function.extend_apply' _ _ l h, q.reward_off P h', mul_zero]
      rfl
  rw [← he, hasSum_extend_zero hinj]
  exact (digit_summable (q.weight_pos (by omega)) (q.weight_sep hS) P).hasSum

theorem haltingValue_degree {S : ℕ} (hS : 4 ≤ S) :
    LeftCE (digitSum (q.weight S) Halts) ∧
    HasRealDegree (digitSum (q.weight S) Halts) (setOracle Halts) ∧
    ¬ IsComputableReal (digitSum (q.weight S) Halts) := by
  have hc := q.weight_comp S
  have hp := q.weight_pos (show 0 < S by omega)
  have hd := q.weight_sep hS
  exact ⟨haltingSum_leftCE hc hp hd, haltingSum_degree hc hp hd,
    haltingSum_not_computable hc hp hd⟩

end Schedule

/-- Absorb any fixed power of the step count into a uniform error base. -/
theorem absorb_step_power {A : ℝ} (hA : 0 ≤ A) (d l : ℕ) :
    ((l : ℝ) + 1) ^ d * A ^ (l + 1) ≤ ((2 : ℝ) ^ d * A) ^ (l + 1) := by
  have h : (l : ℝ) + 1 ≤ (2 : ℝ) ^ (l + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := l + 1)).le
  rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h d) (pow_nonneg hA _)

/-- Iterate the normalized rank inequality. The reward trace defect and the
block Gram defect together are bounded by twice the displayed Gram defect. -/
theorem discounted_payment
    {s a η v : ℝ} {g reward : ℕ → ℝ}
    (hs : 4 ≤ s) (ha : 0 ≤ a) (hsa : 2 * a ^ 2 ≤ s) (hη : 0 ≤ η)
    (hg : ∀ l, g l ≤ 1) (hr : ∀ l, 0 ≤ reward l)
    (hstep : ∀ l : ℕ, s * g l ≤ g (l + 1) + reward (l + 1) +
      2 * s ^ 2 * a ^ (2 * l + 4) * η)
    (hv : HasSum (fun l : ℕ => s⁻¹ ^ (l + 1) * reward (l + 1)) v) :
    g 0 ≤ v + 4 * s * a ^ 4 * η := by
  have hs₀ : 0 < s := by linarith
  let d := s⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr hs₀.le
  let cost := 2 * s * a ^ 4 * η
  have hc : 0 ≤ cost := by dsimp [cost]; positivity
  have hratio : d * a ^ 2 ≤ 1 / 2 := by
    rw [show d * a ^ 2 = a ^ 2 / s by simp [d, div_eq_mul_inv, mul_comm],
      div_le_iff₀ hs₀]
    linarith
  have hdiscount (l : ℕ) :
      d ^ (l + 1) * (2 * s ^ 2 * a ^ (2 * l + 4) * η) ≤ (1/2 : ℝ) ^ l * cost := by
    calc
      _ = (d * a ^ 2) ^ l * cost := by
        rw [mul_pow, pow_succ d, pow_add a, pow_mul a]
        dsimp [d, cost]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hd (pow_nonneg ha 2)) hratio l) hc
  let credit (l : ℕ) := d ^ (l + 1) * reward (l + 1)
  let defect (l : ℕ) := (1/2 : ℝ) ^ l * cost
  have hcancel : d * s = 1 := inv_mul_cancel₀ hs₀.ne'
  have hfinite (L : ℕ) : g 0 ≤ d ^ L * g L +
      (∑ l ∈ Finset.range L, credit l) + ∑ l ∈ Finset.range L, defect l := by
    induction L with
    | zero => simp
    | succ L ih =>
      have h := mul_le_mul_of_nonneg_left (hstep L) (pow_nonneg hd (L + 1))
      have he : d ^ (L + 1) * (s * g L) = d ^ L * g L := by
        rw [pow_succ, mul_assoc (d ^ L), ← mul_assoc d, hcancel, one_mul]
      rw [he, mul_add, mul_add] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h' := hdiscount L
      change d ^ L * g L ≤ d ^ (L + 1) * g (L + 1) + credit L + _ at h
      change _ ≤ defect L at h'
      linarith
  have hs' : d < 1 := (inv_lt_one₀ hs₀).mpr (by linarith)
  have hlim : Tendsto (fun L : ℕ => d ^ L + (v + 2 * cost)) atTop (𝓝 (v + 2 * cost)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hs').add_const (v + 2 * cost)
  have hhalf : HasSum (fun l : ℕ => (1/2 : ℝ) ^ l) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    norm_num at h
    exact h
  have hdtotal : HasSum defect (2 * cost) := hhalf.mul_right cost
  have hfin (L : ℕ) : g 0 ≤ d ^ L + (v + 2 * cost) := by
    have h₁ := mul_le_mul_of_nonneg_left (hg L) (pow_nonneg hd L)
    have h₂ := hv.summable.sum_le_tsum (Finset.range L)
      (fun l _ => mul_nonneg (pow_nonneg hd _) (hr (l + 1)))
    have h₃ := hdtotal.summable.sum_le_tsum (Finset.range L) (fun l _ => by
      change 0 ≤ (1/2 : ℝ) ^ l * cost
      positivity)
    rw [hv.tsum_eq] at h₂
    rw [hdtotal.tsum_eq] at h₃
    linarith [hfinite L]
  have h := ge_of_tendsto hlim (Eventually.of_forall hfin)
  dsimp [cost] at h
  linarith

namespace Schedule

/-- A fixed rational price for the controller, after choosing the feeding integer. -/
def price (A S : ℕ) : ℚ := 4 * S * (A : ℚ) ^ 4 + A

/-- The trace inequality for the complete scalar payment. The premises are the
root comparison, normalized rank payment, and schedule-specific reward bounds. -/
theorem payment_bound (q : Schedule) (P : ℕ → Prop) {A S : ℕ} {η r : ℝ}
    {g φ : ℕ → ℝ} (hS : 4 ≤ S) (hAS : 2 * A ^ 2 ≤ S) (hη : 0 ≤ η)
    (hg : ∀ l, g l ≤ 1) (hroot : r ≤ g 0 + (A : ℝ) * η)
    (hstep : ∀ l : ℕ, (S : ℝ) * g l ≤ g (l + 1) + φ (l + 1) +
      (S : ℝ) ^ 2 * (A : ℝ) ^ (2 * l + 4) * η)
    (hreward : ∀ l : ℕ, φ (l + 1) ≤ q.reward P (l + 1) +
      (A : ℝ) ^ (2 * l + 4) * η) :
    r ≤ digitSum (q.weight S) P + (price A S : ℝ) * η := by
  have hs : (4 : ℝ) ≤ S := by exact_mod_cast hS
  have ha : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hsa : (2 : ℝ) * (A : ℝ) ^ 2 ≤ S := by exact_mod_cast hAS
  have hs₂ : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hp := discounted_payment hs ha hsa hη hg (q.reward_nonneg P) (fun l => by
    have he := mul_nonneg (pow_nonneg ha (2 * l + 4)) hη
    have hm := mul_le_mul_of_nonneg_right hs₂ he
    linarith [hstep l, hreward l]) (q.hasSum_discounted_reward P hS)
  push_cast [price]
  linarith

/-- The feeding integer can be fixed from the growth base before considering
the matrix size, the tuple, or any halting bit. -/
def feeding (A : ℕ) : ℕ := max 4 (2 * A ^ 2)

theorem feeding_four (A : ℕ) : 4 ≤ feeding A := le_max_left _ _

theorem feeding_absorbs (A : ℕ) : 2 * A ^ 2 ≤ feeding A := le_max_right _ _

end Schedule
end Networks.Register

#print axioms Networks.Register.Schedule.haltingValue_degree
#print axioms Networks.Register.Schedule.payment_bound
#print axioms Networks.Register.absorb_step_power
