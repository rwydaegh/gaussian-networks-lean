import Networks.DoveQuestion
import Networks.DovePad
import Networks.DoveWiring

/-! Scalar reduction from a finite matrix system to a finite test.
The polynomial-to-affine step is unconditional. The remaining graph
interface consists of the finite comparisons in `Wiring` and the lifting
of exact affine models to exact context models in `Presentation.Extends`. -/

noncomputable section

namespace Networks.Dove

variable {A L Z V C O : Type}

namespace Linear

/-- A fixed signed expansion. A blank entry encodes zero, an empty inner
entry encodes the identity, and the remaining entries are named projections. -/
structure Padding (p : Linear A) where
  d : ℕ
  k : ℕ
  j : Fin k
  terms : Bits k → Option (Option A)
  pos : 0 < d
  eval : ∀ (T : Type) [Ring T] [Algebra ℚ T] (X : A → T),
    (∑ b, signed (b j) (slotEval X (terms b))) = d • p.eval X

def padding (p : Linear A) : Padding p := by
  apply Classical.choice
  obtain ⟨d,k,j,B,hd,_,h⟩ := p.exists_signed_padding
  exact ⟨⟨d,k,j,B,hd,h⟩⟩

end Linear

/-- The gate can be filled exactly for each zero affine row, once its
commuting spectral questions and its bit-flip signs have been supplied. -/
theorem SignedRow.exists_exact_gate {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (row : SignedRow (Matrix ι ι ℝ) k) (j : Fin k)
    (hp : ∀ u, Projection (row.B u)) (ha : row.affine j = 0) :
    ∃ H, Projection H ∧ H * row.P = 0 ∧ H * row.P' j = row.P' j ∧
      Commute H row.diagonal := by
  obtain ⟨hd, hd'⟩ := row.diagonal_projection
    (fun u => (hp u).selfAdjoint) (fun u => (hp u).idempotent)
  have hn : zeroBits ≠ flip j zeroBits := by
    intro he
    simpa [zeroBits, flip] using congrFun he j
  have hpp : row.P * row.P' j = 0 := by
    rw [P, P', row.X.outcome_mul, ite_eq_right hn]
  obtain ⟨H, hs, hi, hz, hc, hcomm⟩ := exists_projection_extension
    row.diagonal row.P (row.P' j) hd' hd (row.X.outcome_star _) hpp
    ((row.pdp'_eq_zero_iff_affine_eq_zero j).mpr ha)
  exact ⟨H, ⟨hs, hi⟩, hz, hc, hcomm⟩

variable [Fintype V] [Fintype C] [Fintype O]

namespace Contexts

variable (D : Contexts V C O)

/-- A binary variable equal to a specified constant on a whole question. -/
def Forces (v : V) (b : Bool) : Prop :=
  ∃ c : C, ∀ o ∈ D.fibre c, D.inconsistent v (!b) o

/-- A slot is connected to its original projection or to a forced constant. -/
def Connects (name : A → V) (v : V) : Option (Option A) → Prop
  | none => D.Forces v false
  | some none => D.Forces v true
  | some (some a) => v = name a

/-- All the data here refer to named questions and answer comparisons. -/
structure RowWiring (name : A → V) (p : Linear A) where
  row : SignedWiring (D := D) p.padding.k
  bit : row.distinguished = p.padding.j
  connection : ∀ b, D.Connects name (row.term b) (p.padding.terms b)

variable {I : Type} {n : I → ℕ} (F : ∀ i, Occ V O → Expansion.Projection.Assignment (Fin (n i)))

theorem forced_value {v : V} {b : Bool} (h : D.Forces v b) :
    D.quotientPositive F v = if b then 1 else 0 := by
  obtain ⟨c, hc⟩ := h
  have he := D.joint F c
  rw [← mul_one (D.quotientPositive F v), ← he, Finset.mul_sum]
  have hit (o : O) (ho : o ∈ D.fibre c) := D.read_bit F v o b (hc o ho)
  rw [Finset.sum_congr rfl hit]
  cases b <;> simp

theorem connected_value (name : A → V) (v : V) (a : Option (Option A))
    (h : D.Connects name v a) :
    D.quotientPositive F v = Linear.slotEval (fun i => D.quotientPositive F (name i)) a := by
  rcases a with _ | (_ | a)
  · exact D.forced_value F (b := false) h
  · exact D.forced_value F (b := true) h
  · exact congrArg (D.quotientPositive F) (show v = name a from h)

theorem row_zero (name : A → V) (p : Linear A) (W : D.RowWiring name p) :
    p.eval (fun i => D.quotientPositive F (name i)) = 0 := by
  apply D.enforced_zero F
  refine ⟨p.padding.k, W.row, p.padding.d, p.padding.pos, ?_⟩
  rw [← p.padding.eval, SignedRow.affine, W.bit]
  refine Finset.sum_congr rfl fun b _ => congrArg (signed (b p.padding.j)) ?_
  exact D.connected_value F name _ _ (W.connection b)

end Contexts

/-- The upper-bound certificate is purely combinatorial. No equality of
matrices, bound on their errors, or quantitative constant occurs in it. -/
structure Wiring (P : Presentation A L Z) (D : Contexts V C O) where
  name : A → V
  reward : name P.reward = D.reward
  linear : ∀ l, D.RowWiring name (P.linear l)
  zero : ∀ z, D.Separates (name (P.zero z).1) (P.zero z).2.1 (name (P.zero z).2.2)

namespace System

variable {U J : Type} [Fintype U] [Fintype J] [DecidableEq U]
variable (S : System U J)

/-- The finite comparison data alone suffice for a uniform quadratic price. -/
theorem question_sound_of_wiring (D : Contexts V C O) (W : Wiring S.presentation D)
    {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) :
    ∃ K : ℝ, 0 ≤ K ∧ D.test.Sound (v/3) K :=
  S.question_sound D W.name W.reward
    (fun l => D.row_zero D.trials W.name _ (W.linear l)) W.zero hv hs

/-- A lift of the exact affine models provides exact witnesses for the same test. -/
theorem question_test (D : Contexts V C O) (W : Wiring S.presentation D)
    (lift : S.presentation.Extends D)
    {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) (ha : S.Approaches v) :
    ∃ K : ℝ, 0 ≤ K ∧ D.test.Sound (v/3) K ∧ D.test.ExactApproaches (v/3) := by
  obtain ⟨K, hK, hsound⟩ := S.question_sound_of_wiring D W hv hs
  exact ⟨K, hK, hsound, lift.approaches (S.presentation_approaches ha)⟩

#print axioms SignedRow.exists_exact_gate
#print axioms question_sound_of_wiring
#print axioms question_test

end System
end Networks.Dove
