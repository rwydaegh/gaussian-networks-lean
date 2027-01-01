import Networks.DoveVectorBase
import Networks.DoveRestoreAll
import Networks.DoveSoftCompilation
import Networks.DoveSoftLift

/-! One finite question test and one price for a vector of rewards. The
test is fixed before the choice of direction, approximation tolerance,
matrix dimension or point of the body. -/
noncomputable section

namespace Networks.MatrixBody.System

open Networks.Dove Expansion.Projection Capacity.Edge

variable {d : ℕ} [NeZero d] {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
variable (S : MatrixBody.System d V J) {K : Set (Fin d → ℝ)}

abbrev compiled := S.affine.softContexts.test
abbrev answer (j : Fin d) := S.affine.softAnswer (.inr j)

omit [NeZero d] in
private theorem normalize {n : ℕ} (hn : 0 < n) (F : Fin d → Assignment (Fin n))
    (s : Fin d → ℝ) (H C D : ℝ)
    (h : ∑ j, s j * (F j).val.trace ≤
      H / 3 * n + C * (∑ j, s j) * (Real.sqrt n * Real.sqrt D)^2) (hd : 0 ≤ D) :
    ∑ j, s j * rank (F j) ≤ H / 3 + (∑ j, s j) * C * D := by
  simp only [rank, tau, Fintype.card_fin, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hd] at h
  linarith only [h]

/-- The upper estimate applies even to projections that fail to form
measurements. The defect then includes their partition errors. -/
theorem compiled_price (hs : S.PositiveStable K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Fin d → ℝ) (H : ℝ), (∀ j, 0 ≤ s j) → 0 ≤ H →
      H ≤ ∑ j, s j → (∀ x ∈ K, ∑ j, s j * x j ≤ H) →
      ∀ n : ℕ, 0 < n → ∀ F, (∑ j, s j * rank (F (S.answer j))) ≤
        H / 3 + (∑ j, s j) * C * S.compiled.defect (n := n) F := by
  let G := S.affine.softContexts
  let Y (a : S.Name) := graphRep (n := Trial.dim) G.trials (S.affine.softAnswer a)
  have hp (a : S.Name) (i : Trial (Contexts.Occ S.affine.Name
      (S.affine.softFamily.Outcome S.affine.arity))) :
      IsProjection ((Y a).atIndex i) := (i.assign _).property
  obtain ⟨C, hC, h⟩ := S.affine_trace_bound hs (AllScale S.compiled)
    (AllScale.nonneg S.compiled) Y hp S.affine.soft_model
  refine ⟨C, hC, fun s H hpos h0 hsum hsupport n hn F => ?_⟩
  exact normalize hn (fun j => F (S.answer j)) s H C (S.compiled.defect F)
    (h ⟨n,hn,F⟩ s H hpos h0 hsum hsupport) (S.compiled.defect_nonneg F)

theorem compiled_sound (hs : S.PositiveStable K) (hK : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    S.compiled.VectorSound S.answer K := by
  obtain ⟨C,hC,h⟩ := S.compiled_price hs
  refine ⟨C,hC,fun x hx s hspos hmax n hn F => ?_⟩
  have h0 := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (hspos j).le (hK x hx j).1)
  have hsum : ∑ j, s j * x j ≤ ∑ j, s j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hspos j).le (hK x hx j).2
  have h' := h s _ (fun j => (hspos j).le) h0 hsum hmax n hn F
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  linarith only [h']

private theorem choose_threshold {C ε : ℝ} (hc : 0 ≤ C) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t^4 < ε ∧ C * t^2 < ε := by
  let t := min 1 (ε / (C+2))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (C + 2) ≤ ε := (le_div_iff₀ (by positivity : 0 < C+2)).mp (min_le_right _ _)
  have ht4 : t^4 ≤ t := pow_le_of_le_one ht.le ht1 (by decide)
  have hct := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht1 (by decide : (2 : ℕ) ≠ 0)) hc
  exact ⟨t, ht, by nlinarith [mul_nonneg ht.le hc], by nlinarith⟩

theorem compiled_approaches (ha : ∀ x ∈ K, S.Approaches x) :
    S.compiled.VectorApproaches S.answer K := by
  intro x hx ε hε
  obtain ⟨t, ht, ht4, hcost⟩ := choose_threshold S.affine.budget_nonneg hε
  obtain ⟨n, hn, X, hvalid, hd, hx'⟩ := ha x hx (t^4) (by positivity)
  obtain ⟨i, hi, htrace⟩ := S.soft_instance hn X hvalid t ht hd
  refine ⟨_, S.affine.softSize_pos i, S.affine.softWitness i,
    S.affine.softFamily.assignment_partition _ _ i,
    S.affine.softFamily.assignment_within _ _ i, ?_, ?_⟩
  · exact (S.affine.soft_defect i).trans_lt (by rw [hi]; exact hcost)
  · intro j
    rw [answer, Presentation.soft_rank, htrace, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), tau, Fintype.card_fin]
    linarith only [hx' j, ht4, hε]

theorem compile (hs : S.Realizes K) (hK : ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    S.compiled.VectorSound S.answer K ∧ S.compiled.VectorApproaches S.answer K :=
  ⟨S.compiled_sound (S.positiveStable_of_stable hs.1) hK, S.compiled_approaches hs.2⟩

omit [NeZero d] [Fintype V] [DecidableEq V] in
theorem approaches_in_cube {x : Fin d → ℝ} (ha : S.Approaches x) (j : Fin d) :
    0 ≤ x j ∧ x j ≤ 1 := by
  have est (ε : ℝ) (hε : 0 < ε) : -ε ≤ x j ∧ x j ≤ 1 + ε := by
    obtain ⟨n, hn, X, hx, _, he⟩ := ha ε hε
    have hp := (S.focus j).reward_projection (X := X) hx
    let P := X (S.reward j)
    have hP : IsProjection P := hp
    have htrace (A : Mat n) (ha : IsProjection A) : 0 ≤ tau A := by
      simpa only [sqNorm, ha.1, ha.2] using sqNorm_nonneg A
    have hlow := htrace P hP
    have hhigh := htrace _ (complement_projection _ hP)
    simp only [tau, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at hlow hhigh
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [sub_div, div_self hn'.ne'] at hhigh
    have hclose : |P.trace / (n : ℝ) - x j| ≤ ε := he j
    rw [abs_le] at hclose
    constructor <;> linarith
  constructor
  · by_contra! h
    linarith [(est (-x j / 2) (by linarith)).1]
  · by_contra! h
    linarith [(est ((x j - 1) / 2) (by linarith)).2]

/-- The nonnegative part of the support assumption suffices. The input
rank range follows from the sequence of approximate witnesses. -/
theorem compile_positive (hs : S.PositiveStable K) (ha : ∀ x ∈ K, S.Approaches x) :
    S.compiled.VectorSound S.answer K ∧ S.compiled.VectorApproaches S.answer K :=
  ⟨S.compiled_sound hs (fun x hx => S.approaches_in_cube (ha x hx)), S.compiled_approaches ha⟩

theorem compile_of_realizes (hs : S.Realizes K) :
    S.compiled.VectorSound S.answer K ∧ S.compiled.VectorApproaches S.answer K :=
  S.compile_positive (S.positiveStable_of_stable hs.1) hs.2

#print axioms compile
#print axioms compiled_price
#print axioms compile_positive
#print axioms compile_of_realizes

end Networks.MatrixBody.System
