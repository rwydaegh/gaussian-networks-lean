import Capacity.Halting

namespace Capacity.HaltingGap

open Nat.Partrec (Code)

/-- The maximum of the rates at lengths 1 through `n + 1`. The index starts
at zero so the maximum always contains at least one rate. -/
def cappedRate {I : Type*} (R : I → ℕ → ℝ) (i : I) : ℕ → ℝ
  | 0 => R i 1
  | n + 1 => max (cappedRate R i n) (R i (n + 2))

theorem cappedRate_le {I : Type*} {R : I → ℕ → ℝ} {i : I} {v : ℝ}
    (upper : ∀ k, 0 < k → R i k ≤ v) (n : ℕ) : cappedRate R i n ≤ v := by
  induction n with
  | zero => exact upper 1 (by omega)
  | succ n ih => exact max_le ih (upper (n + 2) (by omega))

theorem lt_cappedRate_iff {I : Type*} {R : I → ℕ → ℝ} {i : I} {r : ℝ} (n : ℕ) :
    r < cappedRate R i n ↔ ∃ k, 0 < k ∧ k ≤ n + 1 ∧ r < R i k := by
  induction n with
  | zero =>
    simp only [cappedRate]
    constructor
    · exact fun h => ⟨1, by omega, by omega, h⟩
    · rintro ⟨k, hk, hle, h⟩
      have : k = 1 := by omega
      simpa [this] using h
  | succ n ih =>
    rw [cappedRate, lt_max_iff, ih]
    constructor
    · rintro (⟨k, hk, hle, h⟩ | h)
      · exact ⟨k, hk, by omega, h⟩
      · exact ⟨n + 2, by omega, by omega, h⟩
    · rintro ⟨k, hk, hle, h⟩
      by_cases hsmall : k ≤ n + 1
      · exact Or.inl ⟨k, hk, hsmall, h⟩
      · have : k = n + 2 := by omega
        exact Or.inr (by simpa [this] using h)

/-- The algorithm is only required to return a positive cutoff on the
promised inputs. Rates are normalized by the channel dimension. -/
def HasLengthBound {I : Type*} [Primcodable I] (allowed : I → Prop) (V : I → ℝ)
    (R : I → ℕ → ℝ) (ε : ℚ) : Prop :=
  ∃ bound : I →. ℕ, Partrec bound ∧
    ∀ i, allowed i →
      ∃ N ∈ bound i, 0 < N ∧ V i - (ε : ℝ) ≤ cappedRate R i (N - 1)

variable {I : Type*} [Primcodable I] {V : I → ℝ} {allowed : I → Prop}
    {x : Code → I} {r : Code → QCode} {η : ℚ} {R : I → ℕ → ℝ}

/-- It suffices to approximate every finite capped rate at the one fixed
precision `η / 2` on promised inputs. -/
theorem no_length_bound_of_approximation (h : HaltingGap V allowed x r η)
    (upper : ∀ i, allowed i → ∀ k, 0 < k → R i k ≤ V i)
    (approx : ∃ f : I × ℕ →. QCode, Partrec f ∧
      ∀ i, allowed i → ∀ n,
        ∃ q ∈ f (i, n), |(q.val : ℝ) - cappedRate R i n| ≤ ((η / 2 : ℚ) : ℝ)) :
    ¬ HasLengthBound allowed V R (η / 2) := by
  rintro ⟨bound, hbound, hN⟩
  obtain ⟨f, hf, hq⟩ := approx
  apply h.no_approximation
  refine ⟨fun i => (bound i).bind fun N => f (i, N - 1), ?_, ?_⟩
  · exact hbound.bind (hf.comp (Computable.fst.pair
      (Computable.pred.comp Computable.snd))).to₂
  · intro i hi
    obtain ⟨N, hmem, _, hlow⟩ := hN i hi
    obtain ⟨q, hqmem, hacc⟩ := hq i hi (N - 1)
    refine ⟨q, Part.mem_bind_iff.mpr ⟨N, hmem, hqmem⟩, ?_⟩
    have hu := cappedRate_le (upper i hi) (N - 1)
    rw [abs_le] at hacc ⊢
    push_cast at hacc hlow
    have hp : (0 : ℝ) < η := by exact_mod_cast h.pos
    constructor <;> linarith [hacc.1, hacc.2]

private def finiteAny {A : Type*} (test : A → ℕ → Bool) (a : A) : ℕ → Bool
  | 0 => test a 0
  | n + 1 => finiteAny test a n || test a (n + 1)

private theorem finiteAny_computable {A : Type*} [Primcodable A] {test : A → ℕ → Bool}
    (htest : Computable₂ test) : Computable₂ (finiteAny test) := by
  let step : (A × ℕ) → (ℕ × Bool) → Bool :=
    fun p s => cond s.2 true (test p.1 (s.1 + 1))
  have hc : Computable₂ step := by
    refine Computable₂.mk ?_
    have hprevious : Computable (fun t : (A × ℕ) × (ℕ × Bool) => t.2.2) :=
      Computable.snd.comp Computable.snd
    have hnext : Computable (fun t : (A × ℕ) × (ℕ × Bool) => test t.1.1 (t.2.1 + 1)) :=
      htest.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp (Computable.fst.comp Computable.snd))
    exact hprevious.cond (Computable.const true) hnext
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (htest.comp Computable.fst (Computable.const 0)) hc).of_eq ?_)
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih =>
    change (bif _ then true else test p.1 (n + 1)) =
      (finiteAny test p.1 n || test p.1 (n + 1))
    rw [ih]
    cases finiteAny test p.1 n <;> rfl

/-- Only strict comparisons at individual positive lengths are needed. The
comparator may be partial off the promise. As in `cappedRate`, its natural
index `n` represents the positive length `n + 1`. -/
theorem no_length_bound_of_level_comparisons (h : HaltingGap V allowed x r η)
    (upper : ∀ i, allowed i → ∀ k, 0 < k → R i k ≤ V i)
    (compare : ∃ f : I × ℕ × QCode →. Bool, Partrec f ∧
      ∀ i, allowed i → ∀ n q, ∃ b ∈ f (i, n, q),
        (b = true ↔ (q.val : ℝ) < R i (n + 1))) :
    ¬ HasLengthBound allowed V R (η / 2) := by
  rintro ⟨bound, hbound, hN⟩
  obtain ⟨f, hf, hb⟩ := compare
  choose N hNmem hNpos hNlow using fun c => hN (x c) (h.allowed_x c)
  have hNcomp : Computable N := (hbound.comp h.x_comp).of_eq_tot hNmem
  choose test htestmem htest using fun (c : Code) (n : ℕ) =>
    hb (x c) (h.allowed_x c) n (r c)
  have htestcomp : Computable₂ test := by
    refine Computable₂.mk ((hf.comp ((h.x_comp.comp Computable.fst).pair
      (Computable.snd.pair (h.r_comp.comp Computable.fst)))).of_eq_tot ?_)
    exact fun p => htestmem p.1 p.2
  have cap_spec (c : Code) (n : ℕ) :
      finiteAny test c n = true ↔ ((r c).val : ℝ) < cappedRate R (x c) n := by
    induction n with
    | zero => exact htest c 0
    | succ n ih =>
      rw [finiteAny, Bool.or_eq_true, ih, cappedRate, lt_max_iff, htest c (n + 1)]
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_,
    (finiteAny_computable htestcomp).comp Computable.id (Computable.pred.comp hNcomp), ?_⟩
  funext c
  apply propext
  change (c.eval 0).Dom ↔ finiteAny test c (N c - 1) = true
  rw [cap_spec]
  have hp : (0 : ℝ) < η := by exact_mod_cast h.pos
  have hlo := hNlow c
  have hu := cappedRate_le (upper (x c) (h.allowed_x c)) (N c - 1)
  push_cast at hlo
  symm
  constructor
  · intro hlt
    by_contra hn
    linarith [h.low c hn]
  · intro hc
    linarith [h.high c hc]

end Capacity.HaltingGap
