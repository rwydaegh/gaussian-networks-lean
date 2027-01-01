import Networks.MatrixBody
import Networks.MatrixGlobalDomain

/-! Impose the domains of auxiliary variables by polynomial rows. Only the
named readouts need to be projections at the input to the new system. -/

noncomputable section
namespace Networks.MatrixAux
open MatrixClock MatrixGlobal Dove
open scoped Matrix Matrix.Norms.Frobenius Classical
variable {d n : ℕ} {V J : Type} (S : MatrixBody.System d V J)

def side (v : V) (b : Bool) : Expr V :=
  if b then
    if S.kind v = .proj then exprSub (.var v) (.mul (.var v) (.var v)) else .const 0
  else
    if S.kind v = .contr then .const 0 else exprSub (.var v) (.adj (.var v))

def relaxed : MatrixBody.System d V (J ⊕ V × Bool) where
  kind v := if v ∈ Set.range S.reward then .proj else .contr
  residual := Sum.elim S.residual (fun r => side S r.1 r.2)
  reward := S.reward
  reward_proj j := ite_eq_left (Set.mem_range_self j)

theorem reward_valid {X : V → Dove.Mat n} (hx : (relaxed S).Valid X) (j : Fin d) :
    (S.kind (S.reward j)).Valid (X (S.reward j)) := by
  have hh := hx (S.reward j)
  simpa only [relaxed, Set.mem_range_self, ite_true, S.reward_proj] using hh

theorem side_zero {X : V → Dove.Mat n} (hx : S.Valid X) (v : V) (b : Bool) :
    (side S v b).eval X = 0 := by
  have hv := hx v
  cases h : S.kind v with
  | contr => cases b <;> simp [side, h, Expr.eval]
  | proj =>
    rw [h] at hv
    have hh : Capacity.Edge.IsProjection (X v) := hv
    cases b <;> simp [side, h, Expr.eval, hh.1, hh.2]
  | symm =>
    rw [h] at hv
    have hh : (X v)ᵀ = X v := hv.1
    cases b <;> simp [side, h, Expr.eval, hh]

theorem relaxed_valid {X : V → Dove.Mat n} (hx : S.Valid X) : (relaxed S).Valid X := by
  intro v
  change (if v ∈ Set.range S.reward then Kind.proj else Kind.contr).Valid (X v)
  split
  · next hv =>
      obtain ⟨j,rfl⟩ := hv
      have hh := hx (S.reward j)
      rwa [S.reward_proj] at hh
  · exact (contraction_iff_psd _).mp (kind_contraction (hx v))

variable [Fintype V] [Fintype J]

theorem defect_eq {X : V → Dove.Mat n} (hx : S.Valid X) :
    (relaxed S).defect X = S.defect X := by
  simp [MatrixBody.System.defect, Fintype.sum_sum_type, relaxed, side_zero S hx]

theorem relaxed_approaches {x : Fin d → ℝ} (h : S.Approaches x) :
    (relaxed S).Approaches x := by
  intro ε hε
  obtain ⟨n,hn,X,hx,hdef,hr⟩ := h ε hε
  exact ⟨n,hn,X,relaxed_valid S hx,(defect_eq S hx).trans_le hdef,hr⟩

theorem row_le (X : V → Dove.Mat n) (j : J ⊕ V × Bool) :
    ‖((relaxed S).residual j).eval X‖ ≤ Real.sqrt ((relaxed S).defect X) := by
  unfold MatrixBody.System.defect
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun i => ‖((relaxed S).residual i).eval X‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end Networks.MatrixAux
#print axioms Networks.MatrixAux.relaxed_approaches
