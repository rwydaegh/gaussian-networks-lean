import Capacity.Ties
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! Separate affinity extends a site-score bound from projections to positive contractions. -/

noncomputable section

namespace Capacity.RoundBlocks

open Matrix

variable {K : Type*} [Fintype K] [DecidableEq K]

local notation "Mat" => Matrix K K ℝ

/-- A trace-linear objective on a positive contraction is bounded by its value on
a projection in the contraction's eigenbasis. -/
theorem exists_projection_trace_ge (A X : Mat) (hX : X.PosSemidef)
    (hXle : (1 - X).PosSemidef) :
    ∃ P : Mat, Edge.IsProjection P ∧ Edge.tau (A * X) ≤ Edge.tau (A * P) := by
  let U := hX.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ Mat (star U)
  let x := hX.isHermitian.eigenvalues
  have heX : e X = diagonal x := hX.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (M : Mat) : (e M).trace = M.trace := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have htranspose (M : Mat) : e Mᵀ = (e M)ᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (map_star e M)
  have heXle : (e (1 - X)).PosSemidef := by
    simpa only [e, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hXle.conjTranspose_mul_mul_same (U : Mat)
  rw [map_sub, map_one, heX, ← diagonal_one, diagonal_sub] at heXle
  have hx (i : K) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨hX.eigenvalues_nonneg i, sub_nonneg.mp ((posSemidef_diagonal_iff.mp heXle) i)⟩
  let p (i : K) : ℝ := if 0 ≤ e A i i then 1 else 0
  let P := e.symm (diagonal p)
  have heP : e P = diagonal p := e.apply_symm_apply _
  refine ⟨P, ⟨e.injective ?_, e.injective ?_⟩, ?_⟩
  · change e Pᵀ = e P
    rw [htranspose, heP, diagonal_transpose]
  · change e (P * P) = e P
    rw [map_mul, heP, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : 0 ≤ e A i i <;> simp [p, hi]
  · unfold Edge.tau
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← htrace (A * X), ← htrace (A * P), map_mul, map_mul, heX, heP]
    simp only [trace, diag_apply, mul_diagonal]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : 0 ≤ e A i i
    · simpa [p, hi] using mul_le_mul_of_nonneg_left (hx i).2 hi
    · simpa [p, hi] using mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi) (hx i).1

private def TraceAffine (f : Mat → ℝ) : Prop :=
  ∃ (b : ℝ) (A : Mat), ∀ X, f X = b + Edge.tau (A * X)

omit [DecidableEq K] in
private theorem traceAffine_const (b : ℝ) :
    TraceAffine (fun _ : Mat => b) := by
  exact ⟨b, 0, fun X => by simp [Edge.tau]⟩

omit [DecidableEq K] in
private theorem traceAffine_tau (A : Mat) :
    TraceAffine (fun X => Edge.tau (A * X)) := by
  exact ⟨0, A, fun _ => (zero_add _).symm⟩

omit [DecidableEq K] in
private theorem traceAffine_add {f g : Mat → ℝ}
    (hf : TraceAffine f) (hg : TraceAffine g) :
    TraceAffine (fun X => f X + g X) := by
  obtain ⟨b, A, hA⟩ := hf
  obtain ⟨c, B, hB⟩ := hg
  refine ⟨b + c, A + B, fun X => ?_⟩
  dsimp only
  rw [hA, hB, add_mul]
  simp only [Edge.tau, trace_add]
  ring

omit [DecidableEq K] in
private theorem traceAffine_scale (c : ℝ) {f : Mat → ℝ} (hf : TraceAffine f) :
    TraceAffine (fun X => c * f X) := by
  obtain ⟨b, A, hA⟩ := hf
  refine ⟨c * b, c • A, fun X => ?_⟩
  dsimp only
  rw [hA, Matrix.smul_mul]
  simp only [Edge.tau, trace_smul, smul_eq_mul]
  ring

omit [DecidableEq K] in
private theorem traceAffine_sum {J : Type*} (s : Finset J) (f : J → Mat → ℝ)
    (hf : ∀ j ∈ s, TraceAffine (f j)) :
    TraceAffine (fun X => ∑ j ∈ s, f j X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (traceAffine_const (K := K) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact traceAffine_add (hf j (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {I E : Type*} [Fintype I] [Fintype E]

/-- The diagonal-block score, with one term per directed edge. -/
def siteScore (a : ℝ) (u : I → ℝ) (row col : E → I) (sign : E → Bool) (Q : I → Mat) : ℝ :=
  a + ((∑ i, u i * Edge.tau (Q i)) +
    2 * ∑ e, Ties.sign (sign e) * Edge.tau (Q (row e) * Q (col e))) / Fintype.card I

private theorem siteScore_traceAffine [DecidableEq I] (a : ℝ) (u : I → ℝ)
    (row col : E → I) (sign : E → Bool) (hne : ∀ e, row e ≠ col e)
    (D : I → Mat) (i : I) :
    TraceAffine (fun X => siteScore a u row col sign (Function.update D i X)) := by
  have hlinear (j : I) : TraceAffine (fun X => u j * Edge.tau (Function.update D i X j)) := by
    apply traceAffine_scale
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self, one_mul] using (traceAffine_tau (K := K) 1)
    · simpa only [Function.update_of_ne h] using (traceAffine_const (Edge.tau (D j)))
  have hcross (e : E) : TraceAffine (fun X => Ties.sign (sign e) *
      Edge.tau (Function.update D i X (row e) * Function.update D i X (col e))) := by
    apply traceAffine_scale
    by_cases hr : row e = i
    · have hc : col e ≠ i := fun h => hne e (hr.trans h.symm)
      simpa only [hr, Function.update_self, Function.update_of_ne hc, Edge.tau,
        trace_mul_comm (D (col e))] using (traceAffine_tau (D (col e)))
    · by_cases hc : col e = i
      · simpa only [hc, Function.update_self, Function.update_of_ne hr] using
          (traceAffine_tau (D (row e)))
      · simpa only [Function.update_of_ne hr, Function.update_of_ne hc] using
          (traceAffine_const (Edge.tau (D (row e) * D (col e))))
  unfold siteScore
  simp only [div_eq_inv_mul]
  exact traceAffine_add (traceAffine_const a) (traceAffine_scale _ (traceAffine_add
    (traceAffine_sum Finset.univ _ fun j _ => hlinear j)
    (traceAffine_scale _ (traceAffine_sum Finset.univ _ fun e _ => hcross e))))

/-- Rounding one coordinate at a time gives a tuple of projections with a score at
least as high as that of the positive contractions. -/
theorem exists_siteScore_ge_projection (a : ℝ) (u : I → ℝ) (row col : E → I)
    (sign : E → Bool) (hne : ∀ e, row e ≠ col e) (D : I → Mat)
    (hD : ∀ i, (D i).PosSemidef) (hDle : ∀ i, (1 - D i).PosSemidef) :
    ∃ Q : I → Mat, (∀ i, Edge.IsProjection (Q i)) ∧
      siteScore a u row col sign D ≤ siteScore a u row col sign Q := by
  classical
  have hpartial (s : Finset I) : ∃ Q : I → Mat,
      (∀ i ∈ s, Edge.IsProjection (Q i)) ∧ (∀ i ∉ s, Q i = D i) ∧
        siteScore a u row col sign D ≤ siteScore a u row col sign Q := by
    induction s using Finset.induction_on with
    | empty => exact ⟨D, by simp, fun _ _ => rfl, le_rfl⟩
    | @insert i s hi ih =>
      obtain ⟨Q, hproj, hsame, hle⟩ := ih
      obtain ⟨b, A, haff⟩ := siteScore_traceAffine a u row col sign hne Q i
      obtain ⟨P, hP, htrace⟩ := exists_projection_trace_ge A (D i) (hD i) (hDle i)
      refine ⟨Function.update Q i P, ?_, ?_, hle.trans ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          simpa only [Function.update_self] using hP
        · rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ h))]
          exact hproj j h
      · intro j hj
        have hji : j ≠ i := fun he => hj (he.symm ▸ Finset.mem_insert_self i s)
        rw [Function.update_of_ne hji]
        exact hsame j (fun h => hj (Finset.mem_insert_of_mem h))
      · have hupdate : Function.update Q i (D i) = Q := by
          rw [← hsame i hi, Function.update_eq_self]
        dsimp only at haff
        calc
          siteScore a u row col sign Q = b + Edge.tau (A * D i) := hupdate ▸ haff (D i)
          _ ≤ b + Edge.tau (A * P) := add_le_add_right htrace b
          _ = siteScore a u row col sign (Function.update Q i P) := (haff P).symm
  obtain ⟨Q, hproj, _, hle⟩ := hpartial Finset.univ
  exact ⟨Q, fun i => hproj i (Finset.mem_univ _), hle⟩

/-- A common upper bound on projection tuples also holds on positive contractions. -/
theorem siteScore_le_of_projection (a : ℝ) (u : I → ℝ) (row col : E → I)
    (sign : E → Bool) (hne : ∀ e, row e ≠ col e) {b : ℝ}
    (hQ : ∀ Q : I → Mat, (∀ i, Edge.IsProjection (Q i)) →
      siteScore a u row col sign Q ≤ b) (D : I → Mat)
    (hD : ∀ i, (D i).PosSemidef) (hDle : ∀ i, (1 - D i).PosSemidef) :
    siteScore a u row col sign D ≤ b := by
  obtain ⟨Q, hp, hle⟩ := exists_siteScore_ge_projection a u row col sign hne D hD hDle
  exact hle.trans (hQ Q hp)

end Capacity.RoundBlocks
