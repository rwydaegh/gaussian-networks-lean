import Networks.DoveApproxLift
import Networks.DoveMulti
import Networks.DoveSoftInstances

/-! A valid vector matrix program with small defect gives a soft affine instance. -/

namespace Networks.MatrixBody.System

open Networks.Dove Capacity.Edge Matrix
open scoped Matrix

noncomputable section

private def relabel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : Matrix α α ℝ →⋆ₐ[ℚ] Matrix β β ℝ :=
  (Matrix.reindexStarAlgEquiv ℚ ℝ e).toStarAlgHom

private theorem tau_relabel {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) : tau (relabel e M) = tau M := by
  unfold tau
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e.symm (fun i => M i i)

private theorem sqNorm_relabel {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) :
    sqNorm (relabel e M) = sqNorm M := by
  have ht : (relabel e M)ᵀ = relabel e Mᵀ := rfl
  simp only [sqNorm, ht, ← map_mul, tau_relabel]

private theorem linear_relabel {A α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (Y : A → Matrix α α ℝ) (p : Linear A) :
    p.eval (fun a => relabel e (Y a)) = relabel e (p.eval Y) := by
  induction p <;>
    simp only [Linear.eval, map_zero, map_one, map_add, map_sub, map_mul, map_natCast, map_smul, *]

variable {d : ℕ} [NeZero d] {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
variable (S : MatrixBody.System d V J)

/-- All coordinates of the reward are transferred at once. The soft instance
has exact zero products and normalized squared affine errors at most `t^4`. -/
theorem soft_instance {n : ℕ} (hn : 0 < n) (X : V → Dove.Mat n) (hx : S.Valid X)
    (t : ℝ) (ht : 0 < t) (hd : S.defect X ≤ t ^ 4 * n) :
    ∃ i : S.affine.SoftInstance, i.t = t ∧
      ∀ j, tau (i.X (.inr j)) = tau (X (S.reward j)) / 3 := by
  classical
  let L := S.scalar.approximateLift hn X (show S.scalar.Valid X from hx)
  choose R hproj hone hread htrace using fun j : Fin d =>
    L.extra_reward (S.reward j) (S.reward_proj j)
  let Y : S.Name → LiftMatrix (Fin (n + n)) := Sum.elim L.assignment R
  have hyproj (a : S.Name) : Projection (Y a) := by
    cases a with
    | inl a => exact L.projection a
    | inr j => exact hproj j
  have hyzero (z : S.PairIndex) : S.affine.zeroEval Y z = 0 := by
    rcases z with z | ⟨j, b⟩
    · exact L.zero z
    · cases b
      · exact hone j
      · exact hread j
  have hbound : S.scalar.defect X / (n : ℝ) ≤ t ^ 4 := by
    apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
    exact hd
  have hyrow (l : S.scalar.Line) : sqNorm ((S.affine.linear l).eval Y) ≤ t ^ 4 := by
    change sqNorm (((S.scalar.presentation.linear l).rename Sum.inl).eval Y) ≤ _
    rw [Linear.eval_rename]
    exact (L.linear_bound l).trans hbound
  let e := Fintype.equivFin (Fin 3 × Fin (n + n))
  let i : S.affine.SoftInstance := {
    d := Fintype.card (Fin 3 × Fin (n + n))
    hd := by simp only [Fintype.card_prod, Fintype.card_fin]; positivity
    X := fun a => relabel e (Y a)
    proj := fun a => ⟨by rw [← map_star, (hyproj a).selfAdjoint],
      by rw [← map_mul, (hyproj a).idempotent]⟩
    zero := fun z => by
      have hz := congrArg (relabel e) (hyzero z)
      cases h : (S.affine.zero z).2.1 <;>
        simpa only [Presentation.zeroEval, h, Bool.false_eq_true, ite_false, ite_true,
          map_mul, map_sub, map_one, map_zero] using hz
    t := t
    ht := ht
    rows := fun l => by rw [linear_relabel, sqNorm_relabel]; exact hyrow l
  }
  refine ⟨i, rfl, fun j => ?_⟩
  change tau (relabel e (R j)) = _
  rw [tau_relabel, htrace]

#print axioms soft_instance

end
end Networks.MatrixBody.System
