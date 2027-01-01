import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.SplitIfs

/-! A finite syntax for arithmetic expressions in the row printer. -/
namespace Networks.SeedArith

inductive Expr (ι : Type) where
  | var (i : ι)
  | lit (n : ℕ)
  | add (a b : Expr ι)
  | sub (a b : Expr ι)
  | mul (a b : Expr ι)
  | div (a b : Expr ι)
  | mod (a b : Expr ι)
  | ifZero (test yes no : Expr ι)

variable {X ι : Type}

@[simp] def Expr.eval (v : ι → ℕ) : Expr ι → ℕ
  | .var i => v i
  | .lit n => n
  | .add a b => eval v a + eval v b
  | .sub a b => eval v a - eval v b
  | .mul a b => eval v a * eval v b
  | .div a b => eval v a / eval v b
  | .mod a b => eval v a % eval v b
  | .ifZero t a b => if eval v t = 0 then eval v a else eval v b

def Rep (v : X → ι → ℕ) (f : X → ℕ) : Prop :=
  ∃ e : Expr ι, ∀ x, e.eval (v x) = f x

namespace Rep

variable {v : X → ι → ℕ} {f g h : X → ℕ}

theorem lit (n : ℕ) : Rep v (fun _ => n) := ⟨.lit n, fun _ => rfl⟩
theorem var (i : ι) : Rep v (fun x => v x i) := ⟨.var i, fun _ => rfl⟩

theorem of_eq (hf : Rep v f) (he : ∀ x, f x = g x) : Rep v g := funext he ▸ hf

theorem add (hf : Rep v f) (hg : Rep v g) : Rep v fun x => f x + g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.add a b, fun x => by simp [ha, hb]⟩

theorem sub (hf : Rep v f) (hg : Rep v g) : Rep v fun x => f x - g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.sub a b, fun x => by simp [ha, hb]⟩

theorem mul (hf : Rep v f) (hg : Rep v g) : Rep v fun x => f x * g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.mul a b, fun x => by simp [ha, hb]⟩

theorem div (hf : Rep v f) (hg : Rep v g) : Rep v fun x => f x / g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.div a b, fun x => by simp [ha, hb]⟩

theorem mod (hf : Rep v f) (hg : Rep v g) : Rep v fun x => f x % g x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.mod a b, fun x => by simp [ha, hb]⟩

theorem ifZero (hf : Rep v f) (hg : Rep v g) (hh : Rep v h) :
    Rep v fun x => if f x = 0 then g x else h x := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  obtain ⟨c, hc⟩ := hh
  exact ⟨.ifZero a b c, fun x => by simp [ha, hb, hc]⟩

theorem pow (hf : Rep v f) (n : ℕ) : Rep v fun x => f x ^ n := by
  induction n with
  | zero => simpa only [Nat.pow_zero] using lit (v := v) 1
  | succ n ih => simpa only [Nat.pow_succ] using ih.mul hf

theorem ite_le {p q : X → ℕ} (hp : Rep v p) (hq : Rep v q) (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => if p x ≤ q x then f x else g x :=
  ((hp.sub hq).ifZero hf hg).of_eq fun _ => by simp [Nat.sub_eq_zero_iff_le]


theorem ite_lt {p q : X → ℕ} (hp : Rep v p) (hq : Rep v q) (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => if p x < q x then f x else g x :=
  (hq.ite_le hp hg hf).of_eq fun _ => by split_ifs <;> first | rfl | omega


theorem ite_eq {p q : X → ℕ} (hp : Rep v p) (hq : Rep v q) (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => if p x = q x then f x else g x :=
  (hp.ite_le hq (hq.ite_le hp hf hg) hg).of_eq fun _ => by split_ifs <;> first | rfl | omega

theorem const (n : ℕ) : Rep v (fun _ => n) := lit n

theorem congr (hf : Rep v f) (he : ∀ x, f x = g x) : Rep v g := hf.of_eq he

theorem lt (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => (decide (f x < g x)).toNat :=
  (hf.ite_lt hg (lit 1) (lit 0)).of_eq fun x => by by_cases h : f x < g x <;> simp [h]


theorem eq (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => (decide (f x = g x)).toNat :=
  (hf.ite_eq hg (lit 1) (lit 0)).of_eq fun x => by by_cases h : f x = g x <;> simp [h]


theorem le (hf : Rep v f) (hg : Rep v g) :
    Rep v fun x => (decide (f x ≤ g x)).toNat :=
  (hf.ite_le hg (lit 1) (lit 0)).of_eq fun x => by by_cases h : f x ≤ g x <;> simp [h]

end Rep
end Networks.SeedArith
