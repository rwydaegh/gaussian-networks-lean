import Networks.DoveLinear
import Networks.DoveSigned

/-! Clear denominators in an affine row, then pad its signed terms. -/

namespace Networks.Dove.Linear

noncomputable section

open scoped BigOperators

variable {A R : Type} [Ring R] [Algebra ℚ R]

/-- A common positive denominator, using the product of the term denominators. -/
def denominator (cs : List (ℚ × Option A)) : ℕ :=
  (cs.map fun t => t.1.den).prod

theorem denominator_pos (cs : List (ℚ × Option A)) : 0 < denominator cs := by
  apply List.prod_pos
  intro d hd
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
  exact t.1.den_pos

private theorem den_dvd_denominator {cs : List (ℚ × Option A)}
    {t : ℚ × Option A} (ht : t ∈ cs) : t.1.den ∣ denominator cs :=
  List.dvd_prod (List.mem_map.mpr ⟨t, ht, rfl⟩)

private def clearedCoeff (d : ℕ) (q : ℚ) : ℤ :=
  (d / q.den : ℕ) * q.num

private theorem cast_clearedCoeff {d : ℕ} {q : ℚ} (h : q.den ∣ d) :
    (clearedCoeff d q : ℚ) = (d : ℚ) * q := by
  unfold clearedCoeff
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num q, ← mul_assoc, ← Nat.cast_mul,
    Nat.div_mul_cancel h]

/-- Repeat each term according to the magnitude of its cleared integer
coefficient and attach the coefficient's sign. -/
def signedTerms (d : ℕ) (cs : List (ℚ × Option A)) : List (Bool × Option A) :=
  cs.flatMap fun t =>
    let z := clearedCoeff d t.1
    List.replicate z.natAbs (decide (z < 0), t.2)

private theorem signed_nsmul (z : ℤ) (x : R) :
    z.natAbs • signed (decide (z < 0)) x = (z : ℚ) • x := by
  rw [Int.cast_smul_eq_zsmul]
  cases z <;> simp [signed, add_mul, neg_add_rev]

theorem signedTerms_eval (X : A → R) (d : ℕ) (cs : List (ℚ × Option A))
    (h : ∀ t ∈ cs, t.1.den ∣ d) :
    ((signedTerms d cs).map fun t => signed t.1 (t.2.elim 1 X)).sum =
      d • coeffEval X cs := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  induction cs with
  | nil => simp [signedTerms, coeffEval]
  | cons t cs ih =>
    rcases t with ⟨q, a⟩
    simp only [signedTerms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, coeffEval, smul_add]
    change (clearedCoeff d q).natAbs •
        signed (decide (clearedCoeff d q < 0)) (a.elim 1 X) +
        ((signedTerms d cs).map fun t => signed t.1 (t.2.elim 1 X)).sum =
      (d : ℚ) • (q • a.elim 1 X) + (d : ℚ) • coeffEval X cs
    rw [signed_nsmul, cast_clearedCoeff (h (q, a) (List.mem_cons_self ..)), smul_smul,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

/-- Clear the denominators of an expression and expand the integer weights
into signed repetitions. -/
theorem signedTerms_eval_linear (X : A → R) (p : Linear A) :
    ((signedTerms (denominator p.coefficients) p.coefficients).map
      fun t => signed t.1 (t.2.elim 1 X)).sum = denominator p.coefficients • p.eval X := by
  rw [signedTerms_eval X _ _ (fun _ ht => den_dvd_denominator ht), eval_eq_coeffEval]

/-- In a padded row, an outer `none` denotes a zero term, an inner `none`
denotes the identity, and `some (some a)` denotes the atom `a`. -/
def slotEval (X : A → R) (slot : Option (Option A)) : R :=
  slot.elim 0 (fun a => a.elim 1 X)

private def signedIndex {m : ℕ} (ts : List (Bool × Option A))
    (e : Fin ts.length ↪ Bits m) : Fin ts.length ↪ Bits (m + 1) where
  toFun i := Fin.cons ts[i].1 (e i)
  inj' i j h := e.injective (funext fun b => by
    simpa using congrFun h b.succ)

private def slots {m : ℕ} (ts : List (Bool × Option A))
    (e : Fin ts.length ↪ Bits (m + 1)) (b : Bits (m + 1)) : Option (Option A) := by
  classical
  exact if h : ∃ i, e i = b then some ts[h.choose].2 else none

private theorem slots_index {m : ℕ} (ts : List (Bool × Option A))
    (e : Fin ts.length ↪ Bits (m + 1)) (i : Fin ts.length) :
    slots ts e (e i) = some ts[i].2 := by
  classical
  let h : ∃ j, e j = e i := ⟨i, rfl⟩
  have he : h.choose = i := e.injective h.choose_spec
  rw [slots, dite_eq_left h]
  exact congrArg (fun t : Fin ts.length => some ts[t].2) he

omit [Algebra ℚ R] in
private theorem signed_sum_eq_list (X : A → R) (ts : List (Bool × Option A))
    {m : ℕ} (e : Fin ts.length ↪ Bits m) :
    (∑ b, signed (b 0) (slotEval X (slots ts (signedIndex ts e) b))) =
      (ts.map fun t => signed t.1 (t.2.elim 1 X)).sum := by
  classical
  let g := signedIndex ts e
  let used := Finset.univ.map g
  let f (b : Bits (m + 1)) := signed (b 0) (slotEval X (slots ts g b))
  change (∑ b, f b) = _
  calc
    (∑ b, f b) = ∑ b ∈ used, f b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have h : ¬ ∃ i, g i = b := by
        rintro ⟨i, rfl⟩
        exact hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [f, slots, h, slotEval, signed]
    _ = ∑ i : Fin ts.length, signed ts[i].1 (ts[i].2.elim 1 X) := by
      dsimp only [used]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change signed (g i 0) (slotEval X (slots ts g (g i))) = _
      rw [slots_index]
      rfl
    _ = (ts.map fun t => signed t.1 (t.2.elim 1 X)).sum := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map ts fun t => signed t.1 (t.2.elim 1 X))

/-- Choose enough Boolean coordinates to index all positive and negative
repetitions with one designated sign coordinate. The supply of remaining
coordinates is logarithmic in the length of the signed list. -/
theorem exists_signed_padding (p : Linear A) :
    ∃ (d k : ℕ) (j : Fin k) (B : Bits k → Option (Option A)), 0 < d ∧ 0 < k ∧
      ∀ (T : Type) [Ring T] [Algebra ℚ T] (X : A → T),
        (∑ b, signed (b j) (slotEval X (B b))) = d • p.eval X := by
  let d := denominator p.coefficients
  let ts := signedTerms d p.coefficients
  let m := (Nat.log 2 ts.length).succ
  have hcard : Fintype.card (Fin ts.length) ≤ Fintype.card (Bits m) := by
    simpa [Bits] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ts.length).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨d, m + 1, 0, slots ts (signedIndex ts e), denominator_pos _, Nat.succ_pos _, ?_⟩
  intro T _ _ X
  rw [signed_sum_eq_list X ts e]
  exact signedTerms_eval_linear X p

end

end Networks.Dove.Linear
