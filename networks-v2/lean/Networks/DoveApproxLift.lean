import Networks.DoveApproxLiftDouble
import Networks.DoveApproxLiftNorm
import Networks.DoveRows
import Networks.DoveQuotient
import Networks.Expansion

/-! Lift arbitrary valid tuples to projections with controlled affine residuals. -/

namespace Networks.Dove.System

open Matrix Capacity.Edge
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

variable {V J : Type} (S : System V J) [Fintype V] [Fintype J] [DecidableEq V]
variable {m : ℕ} {U : V → Bool → Mat m}

private def writeAssignment (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) : S.Node → LiftMatrix (Fin m)
  | .inl i => L.e i
  | .inr (.inl _) => L.B
  | .inr (.inr (.inl ((p, b), w))) =>
    if b then L.W (leftIndex p) (rightIndex p) w.val
    else L.P (leftIndex p) (rightIndex p) w.val
  | .inr (.inr (.inr t)) => L.triangle t.val.1 t.val.2.1 t.val.2.2

private theorem asProjection {A : LiftMatrix (Fin m)} (hA : Capacity.Edge.IsProjection A) :
    Projection A :=
  ⟨by rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hA.1], hA.2⟩

private theorem write_projection (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (a : S.Node) :
    Projection (writeAssignment S L a) := by
  apply asProjection
  rcases a with i | (_ | (⟨⟨p, b⟩, w⟩ | t))
  · exact L.e_projection i
  · exact L.B_projection
  · have hp : leftIndex p ≠ rightIndex p := by fin_cases p <;> decide
    cases b
    · exact L.P_projection _ _ _ hp
    · exact L.W_projection _ _ _ hp
  · exact L.triangle_projection _ _ _

private theorem write_base (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (i : Fin 3) :
    writeAssignment S L (S.base i) = L.e i := rfl

private theorem write_port_P (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    writeAssignment S L (S.port p false w) = L.P (leftIndex p) (rightIndex p) w := by
  change L.P (leftIndex p) (rightIndex p) (S.listed w).val = _
  rw [S.listed_of_mem h]

private theorem write_port_W (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    writeAssignment S L (S.port p true w) = L.W (leftIndex p) (rightIndex p) w := by
  change L.W (leftIndex p) (rightIndex p) (S.listed w).val = _
  rw [S.listed_of_mem h]

private theorem write_tri (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (t : ↥S.triples) :
    writeAssignment S L (S.tri t) = L.triangle t.val.1 t.val.2.1 t.val.2.2 := rfl

private theorem write_bonus (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) :
    writeAssignment S L S.bonus = L.B := rfl

private theorem matrix_nat_mul (k : ℕ) (A : LiftMatrix (Fin m)) :
    (k : LiftMatrix (Fin m)) * A = (k : ℝ) • A := by
  rw [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

private theorem write_block (L : ThreeCornerLift (Word.eval U) [] [Letter.pos S.reward false] (decode S.kind U S.reward)) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    S.block (writeAssignment S L) p w = L.T (leftIndex p) (rightIndex p) w := by
  rw [block, write_port_P S L p h, write_base, write_base]
  rw [show (2 : LiftMatrix (Fin m)) * L.P (leftIndex p) (rightIndex p) w =
    (2 : ℝ) • L.P (leftIndex p) (rightIndex p) w from matrix_nat_mul 2 _]
  exact (L.T_row _ _ _).symm

omit [Fintype V] [DecidableEq V] in
private theorem letter_orthogonal (U : V → Bool → Mat m)
    (hU : ∀ i b, IsOrthogonal (U i b)) (g : Letter V) :
    IsOrthogonal (Letter.eval U g) := by
  obtain ⟨i, b, d⟩ := g
  cases d
  · exact hU i b
  · exact (hU i b).transpose

omit [Fintype V] [DecidableEq V] in
private theorem word_orthogonal (U : V → Bool → Mat m)
    (hU : ∀ i b, IsOrthogonal (U i b)) (w : Word V) :
    IsOrthogonal (Word.eval U w) := by
  induction w with
  | nil => simp [IsOrthogonal]
  | cons g w ih =>
    exact (letter_orthogonal U hU g).mul ih

/-- The non-residual rows are exact. Each extra projection variable also has
a readout projection in the lifted space. -/
structure ApproximateLift {d : ℕ} (X : V → Mat d) where
  assignment : S.Node → LiftMatrix (Fin (d + d))
  projection : ∀ a, Projection (assignment a)
  linear : ∀ l : S.Line, (∀ j, l ≠ .inr (.inr (.inr j))) →
    (S.presentation.linear l).eval assignment = 0
  zero : ∀ z, (if (S.presentation.zero z).2.1 then 1 - assignment (S.presentation.zero z).1
      else assignment (S.presentation.zero z).1) * assignment (S.presentation.zero z).2.2 = 0
  residual : ∀ j, sqNorm ((S.presentation.linear (.inr (.inr (.inr j)))).eval assignment) ≤
    sqNorm ((S.residual j).eval X)
  linear_bound : ∀ l, sqNorm ((S.presentation.linear l).eval assignment) ≤ S.defect X / d
  reward_trace : tau (assignment S.presentation.reward) = tau (X S.reward) / 3
  extra_reward : ∀ a, S.kind a = .proj → ∃ B, Projection B ∧
    (1 - assignment (S.port 0 false [])) * B = 0 ∧
    (1 - assignment (S.port 0 false [Letter.pos a false])) * B = 0 ∧
    tau B = tau (X a) / 3

/-- Build the projection assignment on three copies of the doubled space. -/
def approximateLift {d : ℕ} (hd : 0 < d) (X : V → Mat d) (hX : S.Valid X) :
    S.ApproximateLift X := by
  let U := Classical.choose (S.exists_orthogonal_lift_with_errors hd X hX)
  have hU₀ := Classical.choose_spec (S.exists_orthogonal_lift_with_errors hd X hX)
  change (∀ i b, (U i b)ᵀ * U i b = 1) ∧
    (∀ i, S.kind i = .proj → U i false * U i false = 1) ∧
    (∀ j, sqNorm ((S.residual j).eval (decode S.kind U)) = sqNorm ((S.residual j).eval X)) ∧
    (∀ i, tau (decode S.kind U i) = tau (X i)) at hU₀
  obtain ⟨hU, hsq, hnorm, htrace⟩ := hU₀
  have hwords (w : Word V) : (Word.eval U w)ᵀ * Word.eval U w = 1 ∧
      Word.eval U w * (Word.eval U w)ᵀ = 1 := by
    have h := word_orthogonal U hU w
    exact ⟨h, by simpa only [IsOrthogonal, transpose_transpose] using h.transpose⟩
  have hR (a : V) (ha : S.kind a = .proj) : IsProjection (decode S.kind U a) := by
    simp only [decode, ha]
    exact projection_of_orthogonal_involution (hU a false) (hsq a ha)
  have hsign (a : V) (ha : S.kind a = .proj) :
      Word.eval U [Letter.pos a false] = (2 : ℝ) • decode S.kind U a - 1 := by
    rw [Word.eval_singleton, Letter.eval_pos, decode, ha]
    module
  let lift (a : V) (ha : S.kind a = .proj) :=
    threeCornerLift (Word.eval U) hwords [] [Letter.pos a false] (Word.eval_nil U)
      (decode S.kind U a) (hR a ha) (hsign a ha)
  let L := lift S.reward S.reward_proj
  let Y := writeAssignment S L
  have hpart : Y (S.base 0) + Y (S.base 1) + Y (S.base 2) = 1 := by
    simpa only [Y, write_base, Fin.sum_univ_three] using L.partition
  have horth (p : Fin 3) : Y (S.base (leftIndex p)) * Y (S.base (rightIndex p)) = 0 := by
    have hp : leftIndex p ≠ rightIndex p := by fin_cases p <;> decide
    exact L.orthogonal _ _ hp
  have hout (p : Fin 3) (b : Bool) (w : ↥S.words) :
      Y (S.base (outsideIndex p)) * Y (S.port p b w.val) = 0 := by
    have hi : outsideIndex p ≠ leftIndex p := by fin_cases p <;> decide
    have hj : outsideIndex p ≠ rightIndex p := by fin_cases p <;> decide
    cases b
    · simp only [Y, write_base, write_port_P S L p w.property]
      exact L.P_support _ _ _ _ hi hj
    · simp only [Y, write_base, write_port_W S L p w.property]
      exact L.W_support _ _ _ _ hi hj
  have hpair (p : Fin 3) (w : ↥S.words) :
      3 * S.block Y p w.val + 4 * (Y (S.base (leftIndex p)) - Y (S.base (rightIndex p))) =
        5 * (2 * Y (S.port p true w.val) -
          (Y (S.base (leftIndex p)) + Y (S.base (rightIndex p)))) := by
    simp only [Y, write_block S L p w.property, write_port_W S L p w.property, write_base]
    simp only [show ∀ A : LiftMatrix (Fin (d + d)), 2 * A = (2 : ℝ) • A from matrix_nat_mul 2,
      show ∀ A : LiftMatrix (Fin (d + d)), 3 * A = (3 : ℝ) • A from matrix_nat_mul 3,
      show ∀ A : LiftMatrix (Fin (d + d)), 4 * A = (4 : ℝ) • A from matrix_nat_mul 4,
      show ∀ A : LiftMatrix (Fin (d + d)), 5 * A = (5 : ℝ) • A from matrix_nat_mul 5]
    exact L.W_row _ _ _
  have htri (t : ↥S.triples) : 1 + S.block Y 0 t.val.1 + S.block Y 1 t.val.2.1 +
      S.block Y 2 t.val.2.2 = 3 * Y (S.tri t) := by
    obtain ⟨ha, hb, hc⟩ := S.triple_words t.property
    simp only [Y, write_block S L 0 ha, write_block S L 1 hb, write_block S L 2 hc, write_tri]
    exact (L.triangle_row _ _ _ (S.eval_triple U hU hsq t.property)).trans (matrix_nat_mul 3 _).symm
  have hbelow₁ : (1 - Y (S.port 0 false [])) * Y S.bonus = 0 := by
    simp only [Y, write_port_P S L 0 S.nil_mem_words, write_bonus]
    exact L.B_below_one
  have hbelow₂ : (1 - Y (S.port 0 false [Letter.pos S.reward false])) * Y S.bonus = 0 := by
    simp only [Y, write_port_P S L 0 (S.singleton_mem_words _), write_bonus]
    exact L.B_below_readout
  have hlin (l : S.Line) (hl : ∀ j, l ≠ .inr (.inr (.inr j))) :
      (S.presentation.linear l).eval Y = 0 := by
    rcases l with (_ | (⟨p,w⟩ | (t | j)))
    · simpa [presentation, linearRow, sub_eq_zero] using hpart
    · simpa [presentation, linearRow, sub_eq_zero] using hpair p w
    · simpa [presentation, linearRow, sub_eq_zero] using htri t
    · exact (hl j rfl).elim
  have hres (j : J) : sqNorm ((S.presentation.linear (.inr (.inr (.inr j)))).eval Y) ≤
      sqNorm ((S.residual j).eval X) := by
    let row := (S.residual j).expand S.kind
    change sqNorm ((Linear.row (S.tRow 0) row).eval Y) ≤ _
    rw [Linear.eval_row]
    simp only [eval_tRow]
    rw [Affine.algebraEval_congr (Z := L.T 0 1) row (fun t ht =>
      write_block S L 0 (S.prefix_mem_words ht List.prefix_rfl))]
    have hnorm' : sqNorm (Affine.algebraEval (L.T 0 1) row) =
        (2 / 3 : ℝ) * sqNorm (row.eval (Word.eval U)) :=
      threeCornerLift_affine_sqNorm _ _ _ _ _ _ _ _ row
    rw [hnorm', show row.eval (Word.eval U) = (S.residual j).eval (decode S.kind U) from
      Expr.eval_expand S.kind U _, hnorm j]
    exact mul_le_of_le_one_left (Expansion.Projection.sqNorm_nonneg _) (by norm_num)
  refine {
    assignment := Y
    projection := write_projection S L
    linear := hlin
    zero := ?_
    residual := hres
    linear_bound := ?_
    reward_trace := L.B_trace.trans (congrArg (fun t : ℝ => t / 3) (htrace S.reward))
    extra_reward := ?_ }
  · rintro (p | (⟨⟨p,b⟩,w⟩ | b))
    · simpa [presentation, zeroRow] using horth p
    · cases b <;> simpa [presentation, zeroRow] using hout p _ w
    · cases b
      · simpa [presentation, zeroRow] using hbelow₁
      · simpa [presentation, zeroRow] using hbelow₂
  · intro l
    by_cases hj : ∃ j, l = .inr (.inr (.inr j))
    · obtain ⟨j, rfl⟩ := hj
      apply (hres j).trans
      apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
      rw [mul_comm, ← frobenius_norm_sq_eq_dim_mul_sqNorm]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(S.residual j).eval X‖)
        (Finset.mem_univ j)
    · rw [hlin l (fun j h => hj ⟨j, h⟩)]
      simp [sqNorm, tau, div_nonneg (S.defect_nonneg X) (Nat.cast_nonneg _)]
  · intro a ha
    let La := lift a ha
    refine ⟨La.B, asProjection La.B_projection, ?_, ?_,
      La.B_trace.trans (congrArg (fun t : ℝ => t / 3) (htrace a))⟩
    · simp only [Y, write_port_P S L 0 S.nil_mem_words]
      exact La.B_below_one
    · simp only [Y, write_port_P S L 0 (S.singleton_mem_words _)]
      exact La.B_below_readout

end

end Networks.Dove.System
