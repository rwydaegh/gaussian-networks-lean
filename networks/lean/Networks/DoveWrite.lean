import Networks.DoveRows
import Networks.DoveComplete

/-! Exact three-corner lifts realize the finite affine presentation. -/

namespace Networks.Dove.System

open Matrix
open scoped Matrix

noncomputable section

variable {V J : Type} (S : System V J) [Fintype V] [Fintype J] [DecidableEq V]
variable {m : ℕ} {U : V → Bool → Mat m}

private def writeAssignment (L : S.CompleteLift U) : S.Node → LiftMatrix (Fin m)
  | .inl i => L.lift.e i
  | .inr (.inl _) => L.lift.B
  | .inr (.inr (.inl ((p, b), w))) =>
    if b then L.lift.W (leftIndex p) (rightIndex p) w.val
    else L.lift.P (leftIndex p) (rightIndex p) w.val
  | .inr (.inr (.inr t)) => L.lift.triangle t.val.1 t.val.2.1 t.val.2.2

private theorem asProjection {A : LiftMatrix (Fin m)} (hA : Capacity.Edge.IsProjection A) :
    Projection A :=
  ⟨by rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hA.1], hA.2⟩

private theorem write_projection (L : S.CompleteLift U) (a : S.Node) :
    Projection (writeAssignment S L a) := by
  apply asProjection
  rcases a with i | (_ | (⟨⟨p, b⟩, w⟩ | t))
  · exact L.lift.e_projection i
  · exact L.lift.B_projection
  · have hp : leftIndex p ≠ rightIndex p := by fin_cases p <;> decide
    cases b
    · exact L.lift.P_projection _ _ _ hp
    · exact L.lift.W_projection _ _ _ hp
  · exact L.lift.triangle_projection _ _ _

private theorem write_base (L : S.CompleteLift U) (i : Fin 3) :
    writeAssignment S L (S.base i) = L.lift.e i := rfl

private theorem write_port_P (L : S.CompleteLift U) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    writeAssignment S L (S.port p false w) = L.lift.P (leftIndex p) (rightIndex p) w := by
  change L.lift.P (leftIndex p) (rightIndex p) (S.listed w).val = _
  rw [S.listed_of_mem h]

private theorem write_port_W (L : S.CompleteLift U) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    writeAssignment S L (S.port p true w) = L.lift.W (leftIndex p) (rightIndex p) w := by
  change L.lift.W (leftIndex p) (rightIndex p) (S.listed w).val = _
  rw [S.listed_of_mem h]

private theorem write_tri (L : S.CompleteLift U) (t : ↥S.triples) :
    writeAssignment S L (S.tri t) = L.lift.triangle t.val.1 t.val.2.1 t.val.2.2 := rfl

private theorem write_bonus (L : S.CompleteLift U) :
    writeAssignment S L S.bonus = L.lift.B := rfl

private theorem matrix_nat_mul (k : ℕ) (A : LiftMatrix (Fin m)) :
    (k : LiftMatrix (Fin m)) * A = (k : ℝ) • A := by
  rw [← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

private theorem write_block (L : S.CompleteLift U) (p : Fin 3) {w : Word V} (h : w ∈ S.words) :
    S.block (writeAssignment S L) p w = L.lift.T (leftIndex p) (rightIndex p) w := by
  rw [block, write_port_P S L p h, write_base, write_base]
  rw [show (2 : LiftMatrix (Fin m)) * L.lift.P (leftIndex p) (rightIndex p) w =
    (2 : ℝ) • L.lift.P (leftIndex p) (rightIndex p) w from matrix_nat_mul 2 _]
  exact (L.lift.T_row _ _ _).symm

omit [Fintype V] [DecidableEq V] in
private theorem algebraEval_eq_sum (Y : Word V → LiftMatrix (Fin m)) (row : Affine V) :
    Affine.algebraEval Y row = (row.map fun t => (t.1 : ℝ) • Y t.2).sum := by
  induction row with
  | nil => rfl
  | cons t row ih =>
    rcases t with ⟨q, w⟩
    simp only [Affine.algebraEval, List.map_cons, List.sum_cons, ih, Rat.cast_smul_eq_qsmul]

/-- Every complete three-corner lift satisfies all rows of the affine presentation. -/
theorem write_presentation (L : S.CompleteLift U) :
    ∃ X : S.Node → LiftMatrix (Fin m),
      S.presentation.Models X ∧ X S.presentation.reward = L.lift.B := by
  refine ⟨writeAssignment S L, (S.presentation_models_iff _).mpr ?_, rfl⟩
  refine {
    proj := write_projection S L
    partition := ?_
    orthogonal := ?_
    outside := ?_
    pair := ?_
    triangle := ?_
    affine := ?_
    below_one := ?_
    below_readout := ?_ }
  · simpa only [write_base, Fin.sum_univ_three] using L.lift.partition
  · intro p
    have hp : leftIndex p ≠ rightIndex p := by fin_cases p <;> decide
    simpa only [write_base] using L.lift.orthogonal (leftIndex p) (rightIndex p) hp
  · intro p b w hw
    have hi : outsideIndex p ≠ leftIndex p := by fin_cases p <;> decide
    have hj : outsideIndex p ≠ rightIndex p := by fin_cases p <;> decide
    cases b
    · rw [write_base, write_port_P S L p hw]
      exact L.lift.P_support _ _ _ _ hi hj
    · rw [write_base, write_port_W S L p hw]
      exact L.lift.W_support _ _ _ _ hi hj
  · intro p w hw
    rw [write_block S L p hw, write_port_W S L p hw, write_base, write_base]
    simp only [show ∀ A : LiftMatrix (Fin m), 2 * A = (2 : ℝ) • A from matrix_nat_mul 2,
      show ∀ A : LiftMatrix (Fin m), 3 * A = (3 : ℝ) • A from matrix_nat_mul 3,
      show ∀ A : LiftMatrix (Fin m), 4 * A = (4 : ℝ) • A from matrix_nat_mul 4,
      show ∀ A : LiftMatrix (Fin m), 5 * A = (5 : ℝ) • A from matrix_nat_mul 5]
    exact L.lift.W_row _ _ _
  · intro t
    obtain ⟨ha, hb, hc⟩ := S.triple_words t.property
    rw [write_block S L 0 ha, write_block S L 1 hb, write_block S L 2 hc, write_tri]
    exact (L.triangle_row _ t.property).trans (matrix_nat_mul 3 _).symm
  · intro j
    rw [Affine.algebraEval_congr (Z := L.lift.T 0 1) _ (fun t ht =>
      write_block S L 0 (S.prefix_mem_words ht List.prefix_rfl)), algebraEval_eq_sum]
    exact L.residual_row j
  · rw [write_port_P S L 0 S.nil_mem_words, write_bonus]
    exact L.lift.B_below_one
  · rw [write_port_P S L 0 (S.singleton_mem_words _), write_bonus]
    exact L.lift.B_below_readout

end

end Networks.Dove.System
