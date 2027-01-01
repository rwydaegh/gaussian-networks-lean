import Networks.DoveTriple
import Networks.DoveHalf
import Networks.DoveSyntax
import Networks.DoveExact

/-! Quadratic price transfer. The ambient scale is never divided by the rank
of the first corner. In particular the first corner can have rank zero. -/

namespace Networks.Dove

noncomputable section

open Graph Expansion.Projection Capacity.Edge
open scoped Matrix Matrix.Norms.Frobenius

variable {V J I : Type} {n : I → ℕ} {S : System V J} {ε : I → ℝ} {hε : ∀ i, 0 ≤ ε i}

/-- A recovered tuple on a space of dimension `d`. Residuals are required to
vanish in the uniform error quotient. There are no trace estimates among the
hypotheses. The two trace equalities identify the dimension and the reward
of the tuple under extension by zero to the ambient space. -/
structure Reconstruction (S : System V J) (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (B : BoundedFamily n) (α : Type) where
  E : BoundedFamily n
  first : ∀ i, IsProjection (E.atIndex i)
  f : ErrorQuotient n ε hε
  g : ErrorQuotient n ε hε
  words : Words α (quotientMap ε hε E) f g
  r : α
  incl₁ : (words.p12 words.identity).P * quotientMap ε hε B = quotientMap ε hε B
  incl₂ : (words.p12 r).P * quotientMap ε hε B = quotientMap ε hε B
  d : I → ℕ
  dim : ∀ i, (E.atIndex i).trace = (d i : ℝ)
  X : ∀ i, V → Mat (d i)
  valid : ∀ i, S.Valid (X i)
  residual : J → BoundedFamily d
  eval : ∀ j i, (residual j).atIndex i = (S.residual j).eval (X i)
  zero : ∀ j, quotientMap ε hε (residual j) = 0
  R : BoundedFamily n
  proj : ∀ i, IsProjection (R.atIndex i)
  trace : ∀ i, (R.atIndex i).trace = (X i S.reward).trace
  sign : 2 * quotientMap ε hε R = quotientMap ε hε E + words.U r

variable {B : BoundedFamily n} {α : Type}

namespace Reconstruction

variable (M : Reconstruction S ε hε B α)

include M in
theorem dimension_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 3 * (M.d i : ℝ) ≤ (n i : ℝ) + C * (ε i)^2 := by
  obtain ⟨Z, hr, hg⟩ := M.words.exists_three_copies
  have hp : ∀ i, IsProjection ((1 : BoundedFamily n).atIndex i) := by
    intro i
    change IsProjection (1 : Mat (n i))
    simp [IsProjection]
  obtain ⟨C, hC, h⟩ := quotient_gram ε hε hp M.first Z
    (by intro j; rw [map_one, one_mul]) hr hg
  refine ⟨C, hC, fun i => ?_⟩
  have hi := h i
  change (↑(3 : ℕ) : ℝ) * (M.E.atIndex i).trace ≤
    (1 : Mat (n i)).trace + C * (ε i)^2 at hi
  simpa only [M.dim, Nat.cast_ofNat, Matrix.trace_one, Fintype.card_fin] using hi

include M in
theorem reward_bound (hb : ∀ i, IsProjection (B.atIndex i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (B.atIndex i).trace ≤ (M.X i S.reward).trace + C * (ε i)^2 := by
  have hb' : Projection (quotientMap ε hε B) := by
    have he : B = boundedProjection (fun i => B.atIndex i) hb := rfl
    rw [he]
    exact ⟨quotientProjection_star _ _ _ _, quotientProjection_mul_self _ _ _ _⟩
  have hleft := M.words.R₀_mul_readout M.r hb' M.incl₁ M.incl₂ M.sign
  have hright : quotientMap ε hε M.E * quotientMap ε hε B * quotientMap ε hε B =
      quotientMap ε hε M.E * quotientMap ε hε B := by rw [mul_assoc, hb'.idempotent]
  obtain ⟨C, hC, h⟩ := quotient_half_gram ε hε M.proj hb _ hleft hright
    (M.words.reward M.r hb' M.incl₁ M.incl₂).1
  exact ⟨C, hC, fun i => by simpa only [M.trace] using h i⟩

include M in
theorem defect_bound [Fintype J] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, S.defect (M.X i) ≤ C * (ε i)^2 := by
  obtain ⟨C, hC, h⟩ := quotient_zero_sum ε hε M.residual M.zero
  exact ⟨C, hC, fun i => by simpa only [M.eval, System.defect] using h i⟩

/- Two Gram comparisons and the finite matrix price give the factor one third. -/
include M in
theorem trace_bound [Fintype J] {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v)
    (hb : ∀ i, IsProjection (B.atIndex i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (B.atIndex i).trace ≤ v / 3 * n i + C * (ε i)^2 := by
  obtain ⟨C₀, hc₀, h₀⟩ := hs
  obtain ⟨C₁, hc₁, h₁⟩ := M.dimension_bound
  obtain ⟨C₂, hc₂, h₂⟩ := M.reward_bound hb
  obtain ⟨C₃, hc₃, h₃⟩ := M.defect_bound
  refine ⟨C₂ + C₀ * C₃ + (v/3) * C₁, by positivity, fun i => ?_⟩
  have h : (M.X i S.reward).trace ≤ v * M.d i + C₀ * S.defect (M.X i) := by
    rcases Nat.eq_zero_or_pos (M.d i) with hd | hd
    · have : IsEmpty (Fin (M.d i)) := by rw [hd]; infer_instance
      have ht : (M.X i S.reward).trace = 0 := by simp [Matrix.trace]
      rw [ht]
      exact add_nonneg (mul_nonneg hv (Nat.cast_nonneg _))
        (mul_nonneg hc₀ (S.defect_nonneg _))
    · exact h₀ _ hd _ (M.valid i)
  linarith only [h, h₂ i, mul_le_mul_of_nonneg_left (h₁ i) hv,
    mul_le_mul_of_nonneg_left (h₃ i) hc₀]

end Reconstruction

/-- All assignments are taken at once. This choice of index set forces the
price extracted from the quotient to be uniform in the matrix dimension. -/
structure Trial (O : Type) where
  dim : ℕ
  pos : 0 < dim
  assign : O → Assignment (Fin dim)

variable {Q O : Type} [Fintype Q] [Fintype O]

abbrev AllScale (T : QuestionTest Q O) :=
  graphScale T (n := Trial.dim) (fun t : Trial O => t.assign)

abbrev AllScale.nonneg (T : QuestionTest Q O) : ∀ i, 0 ≤ AllScale T i :=
  graphScale_nonneg T (n := Trial.dim) (fun t : Trial O => t.assign)

abbrev AllRep (T : QuestionTest Q O) : BoundedFamily (Trial.dim (O := O)) :=
  graphRep (n := Trial.dim) (fun t : Trial O => t.assign) T.answer

/-- No dimension or error constant is supplied by the reconstruction. -/
theorem sound_of_reconstruction [Fintype J] (T : QuestionTest Q O)
    {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v)
    (M : Reconstruction S (AllScale T) (AllScale.nonneg T) (AllRep T) α) :
    ∃ C : ℝ, 0 ≤ C ∧ T.Sound (v/3) C := by
  obtain ⟨C, hC, h⟩ := M.trace_bound hv hs (fun t => (t.assign T.answer).property)
  refine ⟨C, hC, fun d hd F => ?_⟩
  have ht := h (⟨d, hd, F⟩ : Trial O)
  change (F T.answer).val.trace ≤ v / 3 * (d : ℝ) +
    C * (Real.sqrt d * Real.sqrt (T.defect F)) ^ 2 at ht
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (T.defect_nonneg F)] at ht
  change (F T.answer).val.trace / (Fintype.card (Fin d) : ℝ) ≤ _
  rw [Fintype.card_fin, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  linarith only [ht]

/-- Combine the quadratic upper bound and the exact lift for the same finite
test. This is the scalar, exact-witness version of the reduction. -/
theorem to_question_test {C A : Type} [Fintype C] [Fintype A] [Fintype J]
    (D : Contexts A C O) {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) (ha : S.Approaches v)
    (M : Reconstruction S (AllScale D.test) (AllScale.nonneg D.test) (AllRep D.test) α)
    (lift : ∀ (d : ℕ), 0 < d → ∀ X : V → Mat d, S.Valid X →
      (∀ j, (S.residual j).eval X = 0) →
      ∃ m : ℕ, 0 < m ∧ ∃ W : Contexts.ExactWitness D m,
        rank (W.X D.reward) = tau (X S.reward) / 3) :
    ∃ K : ℝ, 0 ≤ K ∧ D.test.Sound (v/3) K ∧ D.test.ExactApproaches (v/3) := by
  obtain ⟨K, hK, hsound⟩ := sound_of_reconstruction D.test hv hs M
  refine ⟨K, hK, hsound, D.exactApproaches_of_witnesses ?_⟩
  intro δ hδ
  obtain ⟨d, hd, X, hx, hr, hclose⟩ := ha (3 * δ) (by positivity)
  obtain ⟨m, hm, W, hw⟩ := lift d hd X hx hr
  refine ⟨m, hm, W, ?_⟩
  rw [hw, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith only [hclose]

end
end Networks.Dove
