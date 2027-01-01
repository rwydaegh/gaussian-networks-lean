import Networks.Digits
import Networks.GapScale
import Networks.Inverse

/-!
A computable promised gap between a capacity and a benchmark rules out a
uniform additive approximation. The benchmark can vary with the instance.
-/

namespace Networks.GapDecision

open Capacity

variable {α : Type*} [Primcodable α]

/-- Compare two coded rational estimates, accepting when the estimated loss
from the benchmark is less than three halves of the permitted capacity error. -/
def accepts (tolerance benchmark estimate : QCode) : Bool :=
  decide (benchmark.val < (QCode.add estimate (QCode.mul (3, 0, 1) tolerance)).val)

private theorem accepts_comp {tolerance benchmark estimate : ℕ → QCode}
    (ht : Computable tolerance) (hb : Computable benchmark) (he : Computable estimate) :
    Computable (fun n => accepts (tolerance n) (benchmark n) (estimate n)) :=
  QCode.lt_comp.comp hb (QCode.add_comp.comp he (QCode.mul_comp.comp (Computable.const _) ht))

/-- The benchmark and estimate use a common unit. The estimator may diverge
off the image of the construction. -/
theorem no_gap_approximation {build : ℕ → α} (hbuild : Computable build)
    {capacity benchmark : α → ℝ} {tolerance reference : ℕ → QCode}
    (ht : Computable tolerance) (htpos : ∀ n, 0 < (tolerance n).val)
    (hr : Computable reference)
    (href : ∀ n, |((reference n).val : ℝ) - benchmark (build n)| ≤ (tolerance n).val / 4)
    (high : ∀ n, Halts n → capacity (build n) = benchmark (build n))
    (low : ∀ n, ¬ Halts n → capacity (build n) ≤ benchmark (build n) - 3 * (tolerance n).val) :
    ¬ ∃ estimate : α →. QCode, Partrec estimate ∧
      ∀ n, ∃ q ∈ estimate (build n), |(q.val : ℝ) - capacity (build n)| ≤ (tolerance n).val := by
  rintro ⟨estimate, hestimate, hacc⟩
  choose q hq hqacc using hacc
  have hqc : Computable q := (hestimate.comp hbuild).of_eq_tot hq
  apply halts_not_computable
  refine ComputablePred.computable_iff.mpr ⟨_, accepts_comp ht hr hqc, ?_⟩
  funext n
  apply propext
  rw [accepts, decide_eq_true_eq, QCode.val_add, QCode.val_mul, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [show (QCode.val (3, 0, 1) : ℝ) = 3 / 2 by norm_num [QCode.val]]
  have hp : (0 : ℝ) < (tolerance n).val := by exact_mod_cast htpos n
  have hq' := abs_le.mp (hqacc n)
  have hr' := abs_le.mp (href n)
  constructor
  · intro hn
    linarith [high n hn]
  · intro htest
    by_contra hn
    linarith [low n hn]

/-- A computable name of the benchmark gives the required estimate even when
the positive rational tolerance varies with the program. -/
theorem reference_at_tolerance {benchmark : ℕ → ℝ} {tolerance : ℕ → QCode}
    (ht : Computable tolerance) (htpos : ∀ n, 0 < (tolerance n).val)
    {name : ℕ × ℕ → QCode} (hname : Computable name)
    (hfast : ∀ n k, |((name (n, k)).val : ℝ) - benchmark n| ≤ (1/2 : ℝ)^k) :
    ∃ reference : ℕ → QCode, Computable reference ∧
      ∀ n, |((reference n).val : ℝ) - benchmark n| ≤ (tolerance n).val / 4 := by
  refine ⟨fun n => name (n, Decoder.precision (tolerance n)),
    hname.comp (Computable.id.pair (Decoder.precision_comp.comp ht)), fun n => ?_⟩
  have hp : (0 : ℝ) < (tolerance n).val := by exact_mod_cast htpos n
  exact (hfast n _).trans ((Decoder.precision_bound _ (htpos n)).trans (by linarith))

/-- A computable number of copies of a fixed computable rate has a uniform
computable name. The precision accounts for the number of copies. -/
theorem name_of_multiple {count : ℕ → ℕ} (hcount : Computable count)
    {rate : ℝ} (hrate : IsComputableReal rate) :
    ∃ name : ℕ × ℕ → QCode, Computable name ∧
      ∀ n k, |((name (n, k)).val : ℝ) - (count n : ℝ) * rate| ≤ (1/2 : ℝ)^k := by
  obtain ⟨q, hq, hfast⟩ := hrate
  let name (p : ℕ × ℕ) := QCode.mul (count p.1, 0, 0) (q (p.2 + count p.1))
  have hc := hcount.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ))
  refine ⟨name, QCode.mul_comp.comp (hc.pair ((Computable.const 0).pair (Computable.const 0)))
    (hq.comp (Primrec.nat_add.to_comp.comp Computable.snd hc)), fun n k => ?_⟩
  have hn : (count n : ℝ) ≤ 2 ^ count n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := count n)).le
  have hfactor : (count n : ℝ) * (1/2 : ℝ)^count n ≤ 1 := by
    rwa [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
  have hval : ((name (n, k)).val : ℝ) = (count n : ℝ) * (q (k + count n)).val := by
    change ((QCode.mul (count n, 0, 0) (q (k + count n))).val : ℝ) = _
    rw [QCode.val_mul, Rat.cast_mul]
    simp only [QCode.val, Nat.cast_zero, sub_zero, zero_add, div_one, Rat.cast_natCast]
  rw [hval, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ count n)]
  calc
    _ ≤ (count n : ℝ) * (1/2 : ℝ)^(k + count n) :=
      mul_le_mul_of_nonneg_left (hfast _) (by positivity)
    _ ≤ (1/2 : ℝ)^k := by
      rw [pow_add, mul_left_comm]
      exact mul_le_of_le_one_right (by positivity) hfactor

/-- The benchmark in bits for a computable number of pairs of fixed rational
gate gains has a uniform computable name. -/
theorem name_of_gate_pairs {count : ℕ → ℕ} (hcount : Computable count) (h₀ h₁ : ℚ) :
    ∃ name : ℕ × ℕ → QCode, Computable name ∧ ∀ n k,
      |((name (n, k)).val : ℝ) -
        (count n : ℝ) *
          ((Real.log (1 + (h₀ : ℝ)^2) / 2 + Real.log (1 + (h₁ : ℝ)^2) / 2) / Real.log 2)| ≤
        (1/2 : ℝ)^k := by
  have hrate (h : ℚ) : IsComputableReal (Real.log (1 + (h : ℝ)^2) / 2) :=
    ((IsComputableReal.one.add ((IsComputableReal.ratCast h).pow 2)).log (by positivity)).half
  exact name_of_multiple hcount (((hrate h₀).add (hrate h₁)).div IsComputableReal.log_two
    (Real.log_pos (by norm_num)).ne')

/-- The capacity and benchmark are given in nats per use. The estimator,
tolerance and computable benchmark name use bits per use. -/
theorem no_uniform_capacity_approximation {build : ℕ → α} (hbuild : Computable build)
    {capacityNats benchmarkNats : α → ℝ} {tolerance : ℕ → QCode}
    (ht : Computable tolerance) (htpos : ∀ n, 0 < (tolerance n).val)
    {name : ℕ × ℕ → QCode} (hname : Computable name)
    (hfast : ∀ n k, |((name (n, k)).val : ℝ) - benchmarkNats (build n) / Real.log 2| ≤ (1/2 : ℝ)^k)
    (high : ∀ n, Halts n → capacityNats (build n) = benchmarkNats (build n))
    (low : ∀ n, ¬ Halts n → capacityNats (build n) ≤
      benchmarkNats (build n) - 3 * (tolerance n).val * Real.log 2) :
    ¬ ∃ estimate : α →. QCode, Partrec estimate ∧
      ∀ n, ∃ q ∈ estimate (build n),
        |(q.val : ℝ) - capacityNats (build n) / Real.log 2| ≤ (tolerance n).val := by
  obtain ⟨reference, hr, href⟩ := reference_at_tolerance ht htpos hname hfast
  refine no_gap_approximation (capacity := fun i => capacityNats i / Real.log 2)
    (benchmark := fun i => benchmarkNats i / Real.log 2) hbuild ht htpos hr href ?_ ?_
  · intro n hn
    rw [high n hn]
  · intro n hn
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      capacityNats (build n) / Real.log 2 ≤
          (benchmarkNats (build n) - 3 * (tolerance n).val * Real.log 2) / Real.log 2 :=
        div_le_div_of_nonneg_right (low n hn) hlog.le
      _ = benchmarkNats (build n) / Real.log 2 - 3 * (tolerance n).val := by
        rw [sub_div, mul_div_cancel_right₀ _ hlog.ne']

/-- On the constructed instances, testing equality with the benchmark also
decides halting. This requires only a strict loss in the negative branch. -/
theorem no_saturation_decider {build : ℕ → α} (hbuild : Computable build)
    {capacity benchmark : α → ℝ}
    (high : ∀ n, Halts n → capacity (build n) = benchmark (build n))
    (low : ∀ n, ¬ Halts n → capacity (build n) < benchmark (build n)) :
    ¬ ∃ test : α →. Bool, Partrec test ∧
      ∀ n, ∃ b ∈ test (build n), (b = true ↔ capacity (build n) = benchmark (build n)) := by
  rintro ⟨test, htest, hcorrect⟩
  choose b hb hspec using hcorrect
  apply halts_not_computable
  refine ComputablePred.computable_iff.mpr ⟨b, (htest.comp hbuild).of_eq_tot hb, ?_⟩
  funext n
  apply propext
  refine ((hspec n).trans ⟨fun he => ?_, high n⟩).symm
  by_contra hn
  exact (low n hn).ne he

/-- The capacity-gap decision step with the paper's gain-dependent scale.
The admissible inputs include every constructed network. The negative
branch has a loss of `η * F(N) / 32` nats per use. -/
theorem no_gain_scale_approximation {build : ℕ → α} (hbuild : Computable build)
    {allowed : α → Prop} (hallowed : ∀ n, allowed (build n))
    {nodeCount : α → ℕ} {G : ℕ → ℕ}
    (hG : Computable G) (hGpos : ∀ N, 1 ≤ G N)
    (hcount : Computable fun n => nodeCount (build n))
    (hcountPos : ∀ n, 0 < nodeCount (build n))
    {a : ℚ} (ha : 0 < a) {η : ℝ} (haBound : (a : ℝ) < η / (96 * Real.log 2))
    {capacityNats benchmarkNats : α → ℝ} {name : ℕ × ℕ → QCode}
    (hname : Computable name)
    (hfast : ∀ n k, |((name (n, k)).val : ℝ) - benchmarkNats (build n) / Real.log 2| ≤ (1/2 : ℝ)^k)
    (high : ∀ n, Halts n → capacityNats (build n) = benchmarkNats (build n))
    (low : ∀ n, ¬ Halts n → capacityNats (build n) ≤ benchmarkNats (build n) -
      η * (GapScale.scale (nodeCount (build n)) (G (nodeCount (build n))) : ℝ) / 32) :
    ¬ ∃ estimate : α →. QCode, Partrec estimate ∧
      ∀ i, allowed i → ∃ q ∈ estimate i, |(q.val : ℝ) - capacityNats i / Real.log 2| ≤
        (a : ℝ) * (GapScale.scale (nodeCount i) (G (nodeCount i)) : ℝ) := by
  obtain ⟨aCode, haCode⟩ := QCode.surjective_val a
  let F (i : α) := GapScale.scale (nodeCount i) (G (nodeCount i))
  let tolerance (n : ℕ) := QCode.mul aCode (F (build n), 0, 0)
  have ht : Computable tolerance := QCode.mul_comp.comp (Computable.const aCode)
    (((GapScale.computable_scale hG).comp hcount).pair
      ((Computable.const 0).pair (Computable.const 0)))
  have htval (n : ℕ) : ((tolerance n).val : ℝ) = (a : ℝ) * (F (build n) : ℝ) := by
    simp only [tolerance, QCode.val_mul, haCode, Rat.cast_mul]
    simp [QCode.val]
  have hF (n : ℕ) : (0 : ℝ) < F (build n) := by
    exact_mod_cast GapScale.scale_pos (hcountPos n) (hGpos (nodeCount (build n)))
  have htpos (n : ℕ) : 0 < (tolerance n).val := by
    have hr : (0 : ℝ) < (tolerance n).val := by
      rw [htval]
      exact mul_pos (by exact_mod_cast ha) (hF n)
    exact_mod_cast hr
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoef : 3 * (a : ℝ) * Real.log 2 ≤ η / 32 := by
    have hm := (lt_div_iff₀ (show 0 < 96 * Real.log 2 by positivity)).mp haBound
    linarith only [hm]
  have hlow n (hn : ¬ Halts n) :
      capacityNats (build n) ≤ benchmarkNats (build n) - 3 * (tolerance n).val * Real.log 2 := by
    have hgap := mul_le_mul_of_nonneg_right hcoef (hF n).le
    have hsep : 3 * (tolerance n).val * Real.log 2 ≤ η * (F (build n) : ℝ) / 32 := by
      rw [htval]
      convert hgap using 1 <;> ring
    exact (low n hn).trans (sub_le_sub_left hsep _)
  rintro ⟨estimate, hestimate, hacc⟩
  exact no_uniform_capacity_approximation hbuild ht htpos hname hfast high hlow
    ⟨estimate, hestimate, fun n => by simpa only [htval] using hacc (build n) (hallowed n)⟩

end Networks.GapDecision

#print axioms Networks.GapDecision.no_gap_approximation
#print axioms Networks.GapDecision.name_of_gate_pairs
#print axioms Networks.GapDecision.no_uniform_capacity_approximation
#print axioms Networks.GapDecision.no_saturation_decider
#print axioms Networks.GapDecision.no_gain_scale_approximation
