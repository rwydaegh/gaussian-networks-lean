import Networks.EnumSearchBase

/-!
Comparison of rational bounds with certificate rates uses natural powers.
The two signed numerators appear as positive exponents on opposite sides.
-/

namespace Networks.Enum

open Capacity

private def logCompare (x y : QCode) (m : ℕ) : Bool :=
  decide (2 ^ (x.1 * (y.2.2+1)) * (max 1 m) ^ (y.2.1 * (x.2.2+1)) <
    2 ^ (x.2.1 * (y.2.2+1)) * (max 1 m) ^ (y.1 * (x.2.2+1)))

private theorem log_max_one (m : ℕ) : Real.log (max 1 m : ℕ) = Real.log m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hm)]

private theorem logCompare_iff (x y : QCode) (m : ℕ) :
    logCompare x y m = true ↔ (x.val : ℝ) * Real.log 2 < (y.val : ℝ) * Real.log m := by
  have hp : (0 : ℝ) < ↑(max 1 m) := by
    exact_mod_cast (show 0 < max 1 m from lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
  rw [logCompare, decide_eq_true_eq, ← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, log_max_one, QCode.val, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

private theorem logCompare_comp {α : Type*} [Primcodable α]
    {x y : α → QCode} {m : α → ℕ} (hx : Computable x) (hy : Computable y)
    (hm : Computable m) : Computable fun a => logCompare (x a) (y a) (m a) := by
  have hpow : Computable₂ (fun a b : ℕ => a ^ b) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).to_comp
  have hmul := Primrec.nat_mul.to_comp
  have hM := Primrec.nat_max.to_comp.comp (Computable.const 1) hm
  have hdx := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp hx))
  have hdy := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp hy))
  exact Primrec.nat_lt.decide.to_comp.comp
    (hmul.comp (hpow.comp (Computable.const 2) (hmul.comp (Computable.fst.comp hx) hdy))
      (hpow.comp hM (hmul.comp (Computable.fst.comp (Computable.snd.comp hy)) hdx)))
    (hmul.comp (hpow.comp (Computable.const 2)
      (hmul.comp (Computable.fst.comp (Computable.snd.comp hx)) hdy))
      (hpow.comp hM (hmul.comp (Computable.fst.comp hy) hdx)))

/-- Test whether q is a strict lower bound on the certificate's rate in bits. -/
def certificateBelow (k m n : ℕ) (t q : QCode) : Bool :=
  logCompare (QCode.add (QCode.mul (n+1,0,0) q) (k,0,0))
    (QCode.add (1,0,0) (QCode.mul (0,2,0) t)) m

theorem certificateBelow_iff (k m n : ℕ) (t q : QCode) :
    certificateBelow k m n t q = true ↔
      (q.val : ℝ) < certSumRate k m n (t.val : ℝ) / Real.log 2 := by
  rw [certificateBelow, logCompare_iff, certSumRate, lt_div_iff₀ (Real.log_pos (by norm_num)),
    lt_div_iff₀ (by positivity)]
  simp only [QCode.val_add, QCode.val_mul, Rat.cast_add, Rat.cast_mul]
  norm_num [QCode.val]
  constructor <;> intro h <;> linarith only [h]

theorem certificateBelow_comp {α : Type*} [Primcodable α]
    {k m n : α → ℕ} {t q : α → QCode} (hk : Computable k) (hm : Computable m)
    (hn : Computable n) (ht : Computable t) (hq : Computable q) :
    Computable fun a => certificateBelow (k a) (m a) (n a) (t a) (q a) :=
  logCompare_comp
    (QCode.add_comp.comp (QCode.mul_comp.comp ((Computable.succ.comp hn).pair
      (Computable.const (0,0))) hq) (hk.pair (Computable.const (0,0))))
    (QCode.add_comp.comp (Computable.const (1,0,0))
      (QCode.mul_comp.comp (Computable.const (0,2,0)) ht)) hm

end Networks.Enum
