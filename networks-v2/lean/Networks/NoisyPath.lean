import Letters.MessageCounts

/-!
A competing path pays for a different relay index one block after that
index is chosen. Only the indices chosen in the final block have no
corresponding test. All logarithms are natural.
-/

noncomputable section

namespace Networks.NoisyPath

open Real Finset Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {L : ι → Type}
  {b n : ℕ}

abbrev Row (L : ι → Type) := (i : ι) → L i
abbrev Path (L : ι → Type) (B : ℕ) := Fin B → Row L

def changed (t a : Row L) : Finset ι := univ.filter (fun i => a i ≠ t i)

/-- The first block uses the same fixed initial index at each relay. -/
def previousSupport (t a : Path L (b + 1)) : Fin (b + 1) → Finset ι :=
  Fin.cases ∅ (fun j => changed (t j.castSucc) (a j.castSucc))

@[simp] theorem previousSupport_zero (t a : Path L (b + 1)) :
    previousSupport t a 0 = ∅ := by simp [previousSupport]

@[simp] theorem previousSupport_succ (t a : Path L (b + 1)) (j : Fin b) :
    previousSupport t a j.succ = changed (t j.castSucc) (a j.castSucc) := by
  simp [previousSupport]

@[simp] theorem mem_changed (t a : Row L) (i : ι) :
    i ∈ changed t a ↔ a i ≠ t i := by simp [changed]

variable [DecidableEq ι] [∀ i, Fintype (L i)]

/-- At each coordinate the true index has weight one. The total weight of
all alternative indices is at most one. -/
theorem row_mass_le (t : Row L) (cost : ι → ℝ)
    (hc : ∀ i, (Fintype.card (L i) : ℝ) ≤ exp (cost i)) :
    ∑ a : Row L, exp (-(∑ i ∈ changed t a, cost i)) ≤ 2 ^ Fintype.card ι := by
  let f (i : ι) (x : L i) : ℝ := if x ≠ t i then exp (-cost i) else 1
  have hf (i : ι) : ∑ x, f i x ≤ 2 := by
    calc
      _ ≤ ∑ x : L i, ((if x = t i then (1 : ℝ) else 0) + exp (-cost i)) := by
        refine sum_le_sum fun x _ => ?_
        by_cases h : x = t i
        · simp [f, h, (exp_pos _).le]
        · simp [f, h]
      _ ≤ 2 := by
        have h : (Fintype.card (L i) : ℝ) * exp (-cost i) ≤ 1 := by
          rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
          exact hc i
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
          sum_const, card_univ, nsmul_eq_mul]
        linarith
  calc
    _ = ∑ a : Row L, ∏ i, f i (a i) := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib, Real.exp_sum, changed, prod_filter]
    _ = ∏ i, ∑ x, f i x := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : ι, (2 : ℝ) := by
      refine prod_le_prod₀ ?_ (fun i _ => hf i)
      intro i _
      refine sum_nonneg fun x _ => ?_
      unfold f
      split <;> positivity
    _ = _ := by simp

/-- The factor for each block comes from summing over all possible
supports. This estimate is uniform over the true path. -/
theorem path_mass_le {B : ℕ} (t : Path L B) (cost : ι → ℝ)
    (hc : ∀ i, (Fintype.card (L i) : ℝ) ≤ exp (cost i)) :
    ∑ a : Path L B, exp (-(∑ j, ∑ i ∈ changed (t j) (a j), cost i)) ≤
      (2 ^ Fintype.card ι) ^ B := by
  let f (j : Fin B) (x : Row L) := exp (-(∑ i ∈ changed (t j) x, cost i))
  calc
    _ = ∑ a : Path L B, ∏ j, f j (a j) := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib, Real.exp_sum]
    _ = ∏ j, ∑ x, f j x := (Fintype.prod_sum f).symm
    _ ≤ ∏ _j : Fin B, (2 : ℝ) ^ Fintype.card ι := by
      exact prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun j _ => row_mass_le (t j) cost hc)
    _ = _ := by simp

omit [DecidableEq ι] [∀ i, Fintype (L i)] in
/-- The unmatched terminal row costs at most one full row of indices. -/
theorem terminal_cost_le (t a : Path L (b + 1)) (cost : ι → ℝ)
    (hc : ∀ i, 0 ≤ cost i) :
    (∑ j, ∑ i ∈ changed (t j) (a j), cost i) ≤
      (∑ j, ∑ i ∈ previousSupport t a j, cost i) + ∑ i, cost i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => ∑ i ∈ previousSupport t a j, cost i)]
  simp only [previousSupport_zero, sum_empty, zero_add, previousSupport_succ]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hc i))

/-- Total threshold for a competing path when each block of length
`n` must pass every cut test. The dependence on the message is trivial. -/
def threshold {M : Type} (q : Finset ι → ℝ) (n : ℕ)
    (t : Path L (b + 1)) (_m : M) (a : Path L (b + 1)) : ℝ :=
  ∑ j, (n : ℝ) * q (previousSupport t a j)

/-- Total number of supports times the exponential error term, after
paying the cost of the terminal indices. -/
def bound (r : ι → ℝ) (δ : ℝ) (b n : ℕ) : ℝ :=
  exp (-(n : ℝ) * (((b : ℝ) + 1) * δ - ∑ i, r i)) * (2 ^ Fintype.card ι) ^ (b + 1)

omit [DecidableEq ι] [∀ i, Fintype (L i)] in
theorem threshold_lower {M : Type} (q : Finset ι → ℝ) (n : ℕ)
    (t : Path L (b + 1)) (m : M) (a : Path L (b + 1))
    (r : ι → ℝ) (R δ : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ S, R + δ + ∑ i ∈ S, r i ≤ q S) :
    (n : ℝ) * ((b : ℝ) + 1) * (R + δ) - (n : ℝ) * (∑ i, r i) +
      (∑ j, ∑ i ∈ changed (t j) (a j), (n : ℝ) * r i) ≤ threshold q n t m a := by
  have ht := terminal_cost_le t a (fun i => (n : ℝ) * r i)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hr i))
  have hs := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hq (previousSupport t a j)) (Nat.cast_nonneg (α := ℝ) n))
  simp only [mul_add, mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, nsmul_eq_mul] at hs
  rw [mul_sum]
  unfold threshold
  linarith

/-- Summation over the full message alphabet is harmless, since only
incorrect messages will use the fresh-candidate probability estimate. -/
theorem sum_exp_le {M : Type} [Fintype M] (q : Finset ι → ℝ) (n : ℕ)
    (t : Path L (b + 1)) (r : ι → ℝ) (R δ : ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ S, R + δ + ∑ i ∈ S, r i ≤ q S)
    (hL : ∀ i, (Fintype.card (L i) : ℝ) ≤ exp ((n : ℝ) * r i))
    (hM : (Fintype.card M : ℝ) ≤ exp ((n : ℝ) * ((b : ℝ) + 1) * R)) :
    ∑ m : M, ∑ a, exp (-threshold q n t m a) ≤ bound r δ b n := by
  let c := -((n : ℝ) * ((b : ℝ) + 1) * (R + δ)) + (n : ℝ) * (∑ i, r i)
  let d := (2 : ℝ) ^ Fintype.card ι
  have row (m : M) : ∑ a, exp (-threshold q n t m a) ≤ exp c * d ^ (b + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (path_mass_le t (fun i => (n : ℝ) * r i) hL) (exp_pos c).le)
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← exp_add, exp_le_exp]
    dsimp [c]
    linarith [threshold_lower q n t m a r R δ hr hq]
  refine (sum_le_sum (s := univ) (fun m _ => row m)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hM (by unfold d; positivity : 0 ≤ exp c * d ^ (b + 1))).trans ?_
  rw [← mul_assoc, ← exp_add]
  unfold bound
  exact le_of_eq (congrArg (fun z => exp z * d ^ (b + 1)) (by dsimp [c]; ring))

end Networks.NoisyPath
