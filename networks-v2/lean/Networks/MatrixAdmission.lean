import Networks.MatrixTruncateTypes
import Networks.MatrixLowerClock
import Networks.MatrixBody

/-! A computable digit stream for each enumerated rational point. -/
noncomputable section
namespace Networks.MatrixAdmission

open Capacity Networks.MatrixLowerClock Networks.MatrixTruncate Filter
open scoped Topology

def Enumerated {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ g : ℕ → Fin d → QCode, (∀ j, Computable (fun i => g i j)) ∧
    (∀ i j, (g i j).val ∈ Set.Icc (0 : ℚ) 1) ∧
    K = closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ)))

def bit (x : QCode) : Bool := decide (x.val < (show QCode from (1,0,1)).val) |>.not
def advance (x : QCode) : QCode :=
  bif bit x then QCode.add (QCode.add x x) (0,1,0) else QCode.add x x
def rem (x : QCode) (n : ℕ) : QCode := Nat.rec x (fun _ a => advance a) n
def bits (x : QCode) (n : ℕ) := bit (rem x n)

theorem bit_comp : Computable bit :=
  Primrec.not.to_comp.comp (QCode.lt_comp.comp Computable.id (Computable.const (1,0,1)))

theorem advance_comp : Computable advance :=
  Computable.cond bit_comp (QCode.add_comp.comp (QCode.add_comp.comp Computable.id Computable.id)
    (Computable.const (0,1,0))) (QCode.add_comp.comp Computable.id Computable.id)

theorem rem_comp : Computable₂ rem := by
  apply Computable₂.mk
  exact Computable.nat_rec (h := fun _ p => advance p.2) Computable.snd Computable.fst
    (advance_comp.comp (Computable.snd.comp Computable.snd)).to₂

theorem bits_comp : Computable₂ bits :=
  Computable₂.mk (bit_comp.comp (rem_comp.comp Computable.fst Computable.snd))

theorem advance_spec (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) :
    (advance x).val ∈ Set.Icc (0:ℚ) 1 ∧
    (advance x).val + (bitValue (bit x) : ℚ) = 2*x.val := by
  obtain ⟨hl, hu⟩ := hx
  have hh : QCode.val (1,0,1) = 1/2 := by norm_num [QCode.val]
  have hm : QCode.val (0,1,0) = -1 := by norm_num [QCode.val]
  by_cases h : x.val < 1 / 2
  · have hb : bit x = false := by simp only [bit, hh, h, decide_true, Bool.not_true]
    simp only [advance, hb, Bool.cond_false, QCode.val_add, bitValue, Bool.false_eq_true,
      ite_false, Nat.cast_zero, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have hb : bit x = true := by simp only [bit, hh, h, decide_false, Bool.not_false]
    simp only [advance, hb, Bool.cond_true, QCode.val_add, hm, bitValue, ite_true,
      Nat.cast_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem rem_mem (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) (n : ℕ) :
    (rem x n).val ∈ Set.Icc (0:ℚ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact (advance_spec _ ih).1

def tailVal (x : QCode) (i : ℕ) : ℝ := ((rem x i).val : ℝ)

theorem tail_mem (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) (i : ℕ) :
    tailVal x i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := rem_mem x hx i
  exact ⟨by unfold tailVal; exact_mod_cast hl, by unfold tailVal; exact_mod_cast hu⟩

theorem tail_step (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) (i : ℕ) :
    tailVal x (i+1) + (bitValue (bits x i) : ℝ) = 2*tailVal x i := by
  have h := (advance_spec _ (rem_mem x hx i)).2
  change ((advance (rem x i)).val : ℝ) + (bitValue (bit (rem x i)) : ℝ) =
    2 * ((rem x i).val : ℝ)
  exact_mod_cast h

theorem numeral_lt (u : ℕ → Bool) (k i : ℕ) : prefixNumerator u k i < 2 ^ k := by
  induction k generalizing i with
  | zero => simp [prefixNumerator]
  | succ k ih =>
    rw [prefixNumerator, pow_succ]
    have := ih (i+1)
    have h : bitValue (u i) ≤ 1 := by cases u i <;> decide
    have hl := Nat.mul_le_mul_left (2 ^ k) h
    rw [mul_one] at hl
    omega

theorem block (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) (k i : ℕ) :
    (prefixNumerator (bits x) k i : ℝ) + tailVal x (i+k) = base k * tailVal x i := by
  induction k generalizing i with
  | zero => simp [prefixNumerator, base]
  | succ k ih =>
    rw [prefixNumerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show i + (k+1) = i+1+k by omega]
    have h := ih (i+1)
    unfold base at h ⊢
    rw [pow_succ]
    linarith [congrArg (fun z : ℝ => (2 : ℝ)^k * z) (tail_step x hx i)]

variable {d k n : ℕ}

def word (k n : ℕ) (g : Fin d → QCode) : Word d k n := fun i j =>
  ⟨prefixNumerator (bits (g j)) k (k*i.val), numeral_lt _ _ _⟩

theorem word_prefix (g : Fin d → QCode) :
    prefixWord (word k (n+1) g) = word k n g := rfl

theorem lower_identity (g : Fin d → QCode) (hg : ∀ j, (g j).val ∈ Set.Icc (0:ℚ) 1)
    (j : Fin d) (k n : ℕ) :
    lower (word k n g) j + (base k)⁻¹ ^ n * tailVal (g j) (k*n) = ((g j).val : ℝ) := by
  induction n with
  | zero => simp [lower_empty, tailVal, rem]
  | succ n ih =>
    rw [lower_succ, word_prefix, Nat.mul_succ k n, add_assoc, ← mul_add]
    change lower (word k n g) j + (base k)⁻¹ ^ (n + 1) *
      ((prefixNumerator (bits (g j)) k (k*n) : ℝ) + tailVal (g j) (k*n+k)) = _
    rw [block _ (hg j), pow_succ, mul_assoc ((base k)⁻¹ ^ n), ← mul_assoc (base k)⁻¹,
      inv_mul_cancel₀ (base_pos k).ne', one_mul]
    exact ih

theorem in_cube (g : Fin d → QCode) (hg : ∀ j, (g j).val ∈ Set.Icc (0:ℚ) 1)
    (k n : ℕ) : InCube (word k n g) (fun j => ((g j).val : ℝ)) := by
  intro j
  have h := lower_identity g hg j k n
  obtain ⟨hl,hu⟩ := tail_mem _ (hg j) (k*n)
  have hn := pow_nonneg (inv_nonneg.mpr (base_pos k).le) n
  exact ⟨by linarith [mul_nonneg hn hl], by linarith [mul_le_mul_of_nonneg_left hu hn]⟩

theorem stream_eq (x : QCode) (hx : x.val ∈ Set.Icc (0:ℚ) 1) :
    streamValue (bits x) = (x.val : ℝ) := by
  let f (i : ℕ) := (1/2 : ℝ)^i * tailVal x i
  have he (i : ℕ) : (1/2 : ℝ)^(i+1) * (bitValue (bits x i) : ℝ) = f i - f (i+1) := by
    unfold f
    rw [pow_succ]
    linarith [congrArg (fun z : ℝ => (1/2 : ℝ)^i*z) (tail_step x hx i)]
  have hf : Tendsto f atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_ ?_
    · intro i
      exact mul_nonneg (by positivity) (tail_mem x hx i).1
    · intro i
      exact mul_le_of_le_one_right (by positivity) (tail_mem x hx i).2
  have hs : Summable (fun i : ℕ => (1/2 : ℝ)^(i+1) * (bitValue (bits x i) : ℝ)) := by
    have hg : Summable (fun i : ℕ => (1/2 : ℝ)^i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply Summable.of_nonneg_of_le _ _ (by simpa only [pow_succ] using hg.mul_right (1/2 : ℝ))
    · intro i
      positivity
    · intro i
      have hb : (bitValue (bits x i) : ℝ) ≤ 1 := by cases bits x i <;> norm_num [bitValue, *]
      simpa only [mul_one, pow_succ] using mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ (1/2 : ℝ) ^ (i+1))
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  simp_rw [he, Finset.sum_range_sub']
  have h0 : f 0 = (x.val : ℝ) := by simp [f, tailVal, rem]
  simpa only [h0, sub_zero] using (tendsto_const_nhds (x := f 0)).sub hf

end Networks.MatrixAdmission
