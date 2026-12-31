import Mathlib.Computability.Halting
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The final comparisons in the reduction. Inputs outside the promise may diverge. -/

namespace Capacity

/-- A signed numerator given by a difference and a denominator stored minus one.
No validity check or reduction to lowest terms is needed. -/
abbrev QCode := ℕ × ℕ × ℕ

namespace QCode

def val (a : QCode) : ℚ := ((a.1 : ℚ) - a.2.1) / (a.2.2 + 1 : ℚ)

theorem surjective_val : Function.Surjective val := by
  intro q
  refine ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_⟩
  have hn : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  simp only [val, ← Nat.cast_add_one, hd]
  rw [show (q.num.toNat : ℚ) - (-q.num).toNat = (q.num : ℚ) by exact_mod_cast hn]
  exact Rat.num_div_den q

/-- Compare rationals by cross multiplication on naturals. -/
theorem lt_prim : PrimrecRel (fun a b : QCode => a.val < b.val) := by
  have p : Primrec (fun a : QCode => a.1) := Primrec.fst
  have n : Primrec (fun a : QCode => a.2.1) := Primrec.fst.comp Primrec.snd
  have d : Primrec (fun a : QCode => a.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have step : Primrec (fun t : QCode × QCode =>
      t.1.1 * (t.2.2.2 + 1) + t.2.2.1 * (t.1.2.2 + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (p.comp Primrec.fst) (d.comp Primrec.snd))
      (Primrec.nat_mul.comp (n.comp Primrec.snd) (d.comp Primrec.fst))
  apply (Primrec.nat_lt.comp step (step.comp (Primrec.snd.pair Primrec.fst))).of_eq
  intro t
  simp only [val, div_lt_div_iff₀ (by positivity : 0 < (t.1.2.2 : ℚ) + 1)
    (by positivity : 0 < (t.2.2.2 : ℚ) + 1)]
  have hcast : ∀ a b : ℕ, a < b ↔ (a : ℚ) < (b : ℚ) := fun _ _ => by norm_cast
  rw [hcast]
  push_cast
  constructor <;> intro h <;> linarith

theorem lt_comp : Computable₂ (fun a b : QCode => decide (a.val < b.val)) :=
  lt_prim.decide.to_comp

def add (a b : QCode) : QCode :=
  (a.1 * (b.2.2 + 1) + b.1 * (a.2.2 + 1),
   a.2.1 * (b.2.2 + 1) + b.2.1 * (a.2.2 + 1),
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

def mul (a b : QCode) : QCode :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1,
   a.2.2 * b.2.2 + a.2.2 + b.2.2)

@[simp] theorem val_add (a b : QCode) : (add a b).val = a.val + b.val := by
  simp only [val, add, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [show (a.2.2 : ℚ) * b.2.2 + a.2.2 + b.2.2 + 1 =
    (a.2.2 + 1 : ℚ) * (b.2.2 + 1 : ℚ) by ring]
  field_simp
  ring

@[simp] theorem val_mul (a b : QCode) : (mul a b).val = a.val * b.val := by
  simp only [val, mul, Nat.cast_add, Nat.cast_mul]
  rw [show (a.2.2 : ℚ) * b.2.2 + a.2.2 + b.2.2 + 1 =
    (a.2.2 + 1 : ℚ) * (b.2.2 + 1 : ℚ) by ring]
  rw [div_mul_div_comm]
  congr 1
  ring

private theorem p₁ : Primrec (fun t : QCode × QCode => t.1.1) :=
  Primrec.fst.comp Primrec.fst
private theorem p₂ : Primrec (fun t : QCode × QCode => t.2.1) :=
  Primrec.fst.comp Primrec.snd
private theorem n₁ : Primrec (fun t : QCode × QCode => t.1.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
private theorem n₂ : Primrec (fun t : QCode × QCode => t.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private theorem d₁ : Primrec (fun t : QCode × QCode => t.1.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
private theorem d₂ : Primrec (fun t : QCode × QCode => t.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
private theorem den : Primrec (fun t : QCode × QCode =>
    t.1.2.2 * t.2.2.2 + t.1.2.2 + t.2.2.2) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp d₁ d₂) d₁) d₂

theorem add_comp : Computable₂ add := by
  apply Primrec₂.to_comp
  have a := Primrec.succ.comp d₁
  have b := Primrec.succ.comp d₂
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ b) (Primrec.nat_mul.comp p₂ a)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp n₁ b) (Primrec.nat_mul.comp n₂ a)).pair den)

theorem mul_comp : Computable₂ mul := by
  apply Primrec₂.to_comp
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ p₂) (Primrec.nat_mul.comp n₁ n₂)).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ n₂) (Primrec.nat_mul.comp n₁ p₂)).pair den)

end QCode

open Nat.Partrec (Code)

/-- A computable reduction with a uniform gap around a computable threshold. -/
structure HaltingGap {I : Type*} [Primcodable I] (V : I → ℝ) (allowed : I → Prop)
    (x : Code → I) (r : Code → QCode) (η : ℚ) : Prop where
  x_comp : Computable x
  allowed_x : ∀ c, allowed (x c)
  r_comp : Computable r
  pos : 0 < η
  high : ∀ c, (c.eval 0).Dom → (r c).val + 2 * (η : ℝ) ≤ V (x c)
  low : ∀ c, ¬ (c.eval 0).Dom → V (x c) ≤ (r c).val - 2 * (η : ℝ)

namespace HaltingGap

variable {I : Type*} [Primcodable I] {V : I → ℝ} {allowed : I → Prop}
    {x : Code → I} {r : Code → QCode} {η : ℚ}

/-- A partial algorithm must return an accurate rational on every allowed input. -/
theorem no_approximation (h : HaltingGap V allowed x r η) :
    ¬ ∃ f : I →. QCode, Partrec f ∧
      ∀ i, allowed i → ∃ q ∈ f i, |(q.val : ℝ) - V i| ≤ (η : ℝ) := by
  rintro ⟨f, hf, ha⟩
  choose q hq hacc using fun c => ha (x c) (h.allowed_x c)
  have hqcomp : Computable q := (hf.comp h.x_comp).of_eq_tot hq
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_, QCode.lt_comp.comp h.r_comp hqcomp, ?_⟩
  funext c
  apply propext
  simp only [decide_eq_true_eq]
  rw [← Rat.cast_lt (K := ℝ)]
  have hp : (0 : ℝ) < η := by exact_mod_cast h.pos
  have hbound := abs_le.mp (hacc c)
  constructor
  · intro hc
    linarith [h.high c hc]
  · intro hlt
    by_contra hc
    linarith [h.low c hc]

/-- A stream may take arbitrarily long to print each output. We need only that
its terms are upper bounds and come arbitrarily close, with no modulus or
monotonicity requirement. -/
theorem no_upper_enumeration (h : HaltingGap V allowed x r η) :
    ¬ ∃ f : I × ℕ →. QCode, Partrec f ∧
      ∀ i, allowed i → ∃ q : ℕ → QCode,
        (∀ n, q n ∈ f (i, n)) ∧ (∀ n, V i ≤ ((q n).val : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ n, ((q n).val : ℝ) < V i + ε := by
  rintro ⟨f, hf, ha⟩
  choose q hq hu hc using fun c => ha (x c) (h.allowed_x c)
  have hqcomp : Computable (fun t : Code × ℕ => q t.1 t.2) :=
    (hf.comp ((h.x_comp.comp Computable.fst).pair Computable.snd)).of_eq_tot
      fun t => hq t.1 t.2
  let test (c : Code) (n : ℕ) := decide ((q c n).val < (r c).val)
  have htest : Computable₂ test :=
    Computable₂.mk (QCode.lt_comp.comp hqcomp (h.r_comp.comp Computable.fst))
  have hs : Partrec₂ (fun c n => Part.some (test c n)) :=
    (Partrec.some.comp (show Computable (fun t : Code × ℕ => test t.1 t.2) from htest)).to₂
  apply ComputablePred.halting_problem_not_re 0
  apply (Partrec.rfind hs).dom_re.of_eq
  intro c
  have hp : (0 : ℝ) < η := by exact_mod_cast h.pos
  refine (Nat.rfind_dom (p := fun n => Part.some (test c n))).trans ?_
  constructor
  · rintro ⟨n, hn, _⟩ hh
    have hlt : ((q c n).val : ℝ) < (r c).val := by
      rw [Rat.cast_lt]
      simpa [test, eq_comm] using hn
    linarith [hu c n, h.high c hh]
  · intro hn
    obtain ⟨n, hn'⟩ := hc c η hp
    have hlt : (q c n).val < (r c).val := by
      rw [← Rat.cast_lt (K := ℝ)]
      linarith [h.low c hn]
    exact ⟨n, by simp [test, hlt], fun _ => trivial⟩

end HaltingGap
end Capacity
