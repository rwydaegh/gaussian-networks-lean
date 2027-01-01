import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The binary stack arithmetic in the rational controller. The first list element
is the top of the stack. Each digit is 1 or 3, with the top digit in the first
base-four place. The same definitions give rational register values and the
real values used in decoding estimates.
-/

namespace Networks.Stack

variable {F : Type*} [Field F]

def digit (bit : Bool) : F := if bit then 3 else 1

def push (bit : Bool) (x : F) : F := (digit bit + x) / 4

def pop (bit : Bool) (x : F) : F := 4 * x - digit bit

def encode : List Bool → F
  | [] => 0
  | bit :: tail => push bit (encode tail)

@[simp] theorem encode_nil : encode ([] : List Bool) = (0 : F) := rfl

@[simp] theorem encode_cons (bit : Bool) (tail : List Bool) :
    encode (bit :: tail) = push bit (encode tail : F) := rfl

variable [LinearOrder F] [IsStrictOrderedRing F]

@[simp] theorem pop_push (bit : Bool) (x : F) : pop bit (push bit x) = x := by
  unfold pop push
  ring

@[simp] theorem push_pop (bit : Bool) (x : F) : push bit (pop bit x) = x := by
  unfold push pop
  ring

@[simp] theorem pop_encode_cons (bit : Bool) (tail : List Bool) :
    pop bit (encode (bit :: tail)) = (encode tail : F) := by
  rw [encode_cons, pop_push]

/-- The rational register value and its interpretation in an ordered field
use the same base-four expansion. -/
@[simp] theorem cast_encode (stack : List Bool) :
    ((encode stack : ℚ) : F) = encode stack := by
  induction stack with
  | nil => simp
  | cons bit tail ih =>
    cases bit <;> norm_num [push, digit, ih]

theorem encode_range (stack : List Bool) : 0 ≤ (encode stack : F) ∧ encode stack < (1 : F) := by
  induction stack with
  | nil => simp
  | cons bit tail bounds =>
    rcases bounds with ⟨hl, hu⟩
    cases bit <;> simp only [encode_cons, push, digit, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith

def top (stack : List Bool) : Option Bool := stack.head?

def centre : Option Bool → F
  | none => 0
  | some false => 3 / 8
  | some true => 7 / 8

@[simp] theorem cast_centre (label : Option Bool) :
    ((centre label : ℚ) : F) = centre label := by
  rcases label with _ | bit
  · simp [centre]
  · cases bit <;> norm_num [centre]

theorem correct_centre (stack : List Bool) :
    |(encode stack : F) - centre (top stack)| ≤ 1 / 8 := by
  cases stack with
  | nil => simp [top, centre]
  | cons bit tail =>
    rcases encode_range (F := F) tail with ⟨hl, hu⟩
    cases bit <;> simp [top, centre, push, digit, abs_le] <;> constructor <;> linarith

theorem wrong_centre (stack : List Bool) (label : Option Bool) (h : label ≠ top stack) :
    (1 / 4 : F) ≤ |encode stack - centre label| := by
  rw [le_abs]
  cases stack with
  | nil =>
    cases label with
    | none => exact (h rfl).elim
    | some bit => cases bit <;> norm_num [centre]
  | cons bit tail =>
    rcases encode_range (F := F) tail with ⟨hl, hu⟩
    cases label with
    | none =>
      cases bit <;> left <;> simp [centre, push, digit] <;> linarith
    | some other =>
      cases bit <;> cases other
      · exact (h rfl).elim
      · right
        simp [centre, push, digit]
        linarith
      · left
        simp [centre, push, digit]
        linarith
      · exact (h rfl).elim

/-- If the wrong-label residual has a centred term bounded by one eighth
of the label mass, the separation absorbs that term. The mass can be the
norm of a label projection restricted to a level. -/
theorem wrong_label_mass_le (stack : List Bool) (label : Option Bool)
    (hlabel : label ≠ top stack) {mass centred residual : F}
    (hmass : 0 ≤ mass) (hcentred : centred ≤ mass)
    (hresidual : |encode stack - centre label| * mass ≤ centred / 8 + residual) :
    mass ≤ 8 * residual := by
  have hgap := mul_le_mul_of_nonneg_right (wrong_centre (F := F) stack label hlabel) hmass
  linarith

/-- The gap between the centre bounds allows the radius 3/16 as a threshold
for perturbations of size strictly below 1/16. -/
theorem stable_centre_test (stack : List Bool) (x : F)
    (hx : |x - encode stack| < 1 / 16) (label : Option Bool) :
    |x - centre label| < 3 / 16 ↔ label = top stack := by
  have triangle (a b c : F) : |a - c| ≤ |a - b| + |b - c| := by
    convert abs_add_le (a - b) (b - c) using 1; ring_nf
  constructor
  · intro h
    by_contra hn
    have hg := wrong_centre (F := F) stack label hn
    have ht := triangle (encode stack) x (centre label)
    rw [abs_sub_comm (encode stack) x] at ht
    linarith
  · rintro rfl
    have hg := correct_centre (F := F) stack
    have ht := triangle x (encode stack) (centre (top stack))
    linarith

/-- The label test across all stack registers. -/
theorem stable_label_test {ι : Type*} (contents : ι → List Bool) (x : ι → F)
    (hx : ∀ i, |x i - encode (contents i)| < 1 / 16) (label : ι → Option Bool) :
    (∀ i, |x i - centre (label i)| < 3 / 16) ↔ label = fun i => top (contents i) := by
  constructor
  · intro h
    funext i
    exact (stable_centre_test (contents i) (x i) (hx i) (label i)).mp (h i)
  · rintro rfl i
    exact (stable_centre_test (contents i) (x i) (hx i) _).mpr rfl

/-- An affine register update reads at most one old register. A different
source register implements copying, and coefficient zero implements reset. -/
structure Update (ι : Type*) where
  source : ι
  slope : ℚ
  offset : ℚ

namespace Update

def apply {ι : Type*} (u : Update ι) (x : ι → F) : F :=
  (u.slope : F) * x u.source + (u.offset : F)

def copy {ι : Type*} (i : ι) : Update ι := ⟨i, 1, 0⟩

def reset {ι : Type*} (i : ι) : Update ι := ⟨i, 0, 0⟩

def push {ι : Type*} (i : ι) (bit : Bool) : Update ι := ⟨i, 1 / 4, digit bit / 4⟩

def pop {ι : Type*} (i : ι) (bit : Bool) : Update ι := ⟨i, 4, -digit bit⟩

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem apply_copy {ι : Type*} (i : ι) (x : ι → F) : (copy i).apply x = x i := by
  simp [copy, apply]

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem apply_reset {ι : Type*} (i : ι) (x : ι → F) : (reset i).apply x = 0 := by
  simp [reset, apply]

@[simp] theorem apply_push {ι : Type*} (i : ι) (bit : Bool) (x : ι → F) :
    (push i bit).apply x = Stack.push bit (x i) := by
  cases bit <;> norm_num [apply, push, Stack.push, digit] <;> ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
@[simp] theorem apply_pop {ι : Type*} (i : ι) (bit : Bool) (x : ι → F) :
    (pop i bit).apply x = Stack.pop bit (x i) := by
  cases bit <;> norm_num [apply, pop, Stack.pop, digit] <;> ring

theorem copy_slope {ι : Type*} (i : ι) : |(copy i).slope| ≤ 4 := by norm_num [copy]

theorem reset_slope {ι : Type*} (i : ι) : |(reset i).slope| ≤ 4 := by norm_num [reset]

theorem push_slope {ι : Type*} (i : ι) (bit : Bool) : |(push i bit).slope| ≤ 4 := by
  norm_num [push]

theorem pop_slope {ι : Type*} (i : ι) (bit : Bool) : |(pop i bit).slope| ≤ 4 := by
  norm_num [pop]

theorem apply_error {ι : Type*} (u : Update ι) (x y : ι → F) :
    |u.apply y - u.apply x| = |(u.slope : F)| * |y u.source - x u.source| := by
  unfold apply
  rw [← abs_mul]
  congr 1
  ring

/-- Apply the exact affine map to the ideal registers and an update with
per-register error at most `ε` to the observed registers. All assignments
read the previous register vector. -/
theorem step_error {ι : Type*} (u : ι → Update ι) (x y y' : ι → F) (δ ε : F)
    (hs : ∀ i, |(u i).slope| ≤ 4)
    (hxy : ∀ i, |y i - x i| ≤ δ)
    (hupdate : ∀ i, |y' i - (u i).apply y| ≤ ε) (i : ι) :
    |y' i - (u i).apply x| ≤ 4 * δ + ε := by
  have hs' : |((u i).slope : F)| ≤ 4 := by exact_mod_cast hs i
  have hdiff := (u i).apply_error x y
  have hprod := mul_le_mul hs' (hxy (u i).source) (abs_nonneg _) (by norm_num : (0 : F) ≤ 4)
  have heq : y' i - (u i).apply x = (y' i - (u i).apply y) + ((u i).apply y - (u i).apply x) := by
    ring
  calc
    |y' i - (u i).apply x| ≤ |y' i - (u i).apply y| + |(u i).apply y - (u i).apply x| :=
      heq ▸ abs_add_le _ _
    _ ≤ ε + 4 * δ := add_le_add (hupdate i) (hdiff.symm ▸ hprod)
    _ = 4 * δ + ε := add_comm _ _

/-- Iterate the one-step estimate on a fixed sequence of simultaneous updates.
The perturbation budget can vary from tick to tick. -/
theorem run_error {ι : Type*} (u : ℕ → ι → Update ι) (x y : ℕ → ι → F)
    (budget ε : ℕ → F)
    (hs : ∀ n i, |(u n i).slope| ≤ 4)
    (hstart : ∀ i, |y 0 i - x 0 i| ≤ budget 0)
    (hx : ∀ n i, x (n + 1) i = (u n i).apply (x n))
    (hy : ∀ n i, |y (n + 1) i - (u n i).apply (y n)| ≤ ε n)
    (hbudget : ∀ n, 4 * budget n + ε n ≤ budget (n + 1)) :
    ∀ n i, |y n i - x n i| ≤ budget n := by
  intro n
  induction n with
  | zero => exact hstart
  | succ n ih =>
    intro i
    rw [hx n i]
    exact (step_error (u n) (x n) (y n) (y (n + 1)) (budget n) (ε n)
      (hs n) ih (hy n) i).trans (hbudget n)

/-- With a constant per-tick error, the previous errors enter with a
geometric weight. -/
theorem run_error_uniform {ι : Type*} (u : ℕ → ι → Update ι) (x y : ℕ → ι → F)
    (δ ε : F)
    (hs : ∀ n i, |(u n i).slope| ≤ 4)
    (hstart : ∀ i, |y 0 i - x 0 i| ≤ δ)
    (hx : ∀ n i, x (n + 1) i = (u n i).apply (x n))
    (hy : ∀ n i, |y (n + 1) i - (u n i).apply (y n)| ≤ ε) :
    ∀ n i, |y n i - x n i| ≤ 4 ^ n * δ + (4 ^ n - 1) / 3 * ε := by
  apply run_error u x y (fun n => 4 ^ n * δ + (4 ^ n - 1) / 3 * ε) (fun _ => ε) hs
  · simpa using hstart
  · exact hx
  · exact hy
  · intro n
    apply le_of_eq
    rw [pow_succ]
    ring

end Update

end Networks.Stack
