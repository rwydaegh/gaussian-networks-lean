import Networks.RangeCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
Strict comparisons with the exponential of a coded rational are enumerable by searching
rational lower bounds. This gives both strict cuts of the logarithm on positive inputs.
-/

namespace Networks.Range

open Capacity Filter
open scoped Topology

private theorem lt_exp_iff_exists_pow (r x : ℝ) :
    r < Real.exp x ↔ ∃ n : ℕ, -(n : ℝ) < x ∧ r < (1 + x / n) ^ n := by
  constructor
  · intro h
    have hlarge : ∀ᶠ n : ℕ in atTop, -x < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (-x)
    have hclose := (Real.tendsto_one_add_div_pow_exp x).eventually_const_lt h
    obtain ⟨n, hn, hr⟩ := (hlarge.and hclose).exists
    exact ⟨n, by linarith, hr⟩
  · rintro ⟨n, hn, hr⟩
    exact hr.trans_le (Real.one_add_div_pow_le_exp hn.le)

private theorem re_lt_exp {α : Type} [Primcodable α] {f g : α → ℝ}
    (hf : QR f) (hg : QR g) : REPred (fun a => f a < Real.exp (g a)) := by
  let base (p : α × ℕ) : ℝ := 1 + g p.1 / p.2
  have hn : QR (fun p : α × ℕ => (p.2 : ℝ)) := QR.natCast Computable.snd
  have hg' : QR (fun p : α × ℕ => g p.1) := hg.comp Computable.fst
  have hf' : QR (fun p : α × ℕ => f p.1) := hf.comp Computable.fst
  have hbase : QR base := by
    simpa only [base, Rat.cast_one] using (QR.const 1).add (hg'.div hn)
  have hpow : QR (fun p : α × ℕ => base p ^ p.2) := hbase.natPow Computable.snd
  have hlarge : REPred (fun p : α × ℕ => -(p.2 : ℝ) < g p.1) :=
    re_of_computable (hn.neg.lt hg')
  have hclose : REPred (fun p : α × ℕ => f p.1 < base p ^ p.2) :=
    re_of_computable (hf'.lt hpow)
  exact (re_exists
    (R := fun a (n : ℕ) => -(n : ℝ) < g a ∧ f a < base (a, n) ^ n)
    (re_and hlarge hclose)).of_eq (fun a => (lt_exp_iff_exists_pow (f a) (g a)).symm)

/-- The logarithm of a uniformly coded positive rational family has enumerable strict cuts. -/
theorem QR.log {α : Type} [Primcodable α] {f : α → ℝ}
    (hf : QR f) (hp : ∀ a, 0 < f a) : Effective (fun a => Real.log (f a)) := by
  have hf' : QR (fun p : α × QCode => f p.1) := hf.comp Computable.fst
  have hq : QR (fun p : α × QCode => (p.2.val : ℝ)) := QR.code Computable.snd
  have hinv : QR (fun p : α × QCode => 1 / f p.1) := by
    simpa only [Rat.cast_one] using (QR.const 1).div hf'
  refine ⟨(re_lt_exp hinv hq.neg).of_eq ?_, (re_lt_exp hf' hq).of_eq ?_⟩
  · intro p
    change 1 / f p.1 < Real.exp (-(p.2.val : ℝ)) ↔ (p.2.val : ℝ) < Real.log (f p.1)
    rw [one_div, Real.exp_neg, inv_lt_inv₀ (hp p.1) (Real.exp_pos _),
      Real.lt_log_iff_exp_lt (hp p.1)]
  · intro p
    exact (Real.log_lt_iff_lt_exp (hp p.1)).symm

end Networks.Range
