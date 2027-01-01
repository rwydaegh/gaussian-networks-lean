import Networks.MatrixBody
import Networks.DoveCompilation

/-! A common polynomial system and one extra affirmative variable for
each reward coordinate. No extra copies of the polynomial variables are
introduced when there are several rewards. -/
noncomputable section

namespace Networks.Dove.Linear

variable {A B R : Type} [Ring R] [Algebra ℚ R]

def rename (f : A → B) : Linear A → Linear B
  | .zero => .zero
  | .one => .one
  | .atom a => .atom (f a)
  | .add p q => .add (rename f p) (rename f q)
  | .sub p q => .sub (rename f p) (rename f q)
  | .natMul n p => .natMul n (rename f p)
  | .scale c p => .scale c (rename f p)

@[simp] theorem eval_rename (f : A → B) (X : B → R) (p : Linear A) :
    (rename f p).eval X = p.eval (fun a => X (f a)) := by
  induction p <;> simp only [rename, eval, *]

end Networks.Dove.Linear

namespace Networks.MatrixBody.System

open Networks.Dove
variable {d : ℕ} [NeZero d] {V J : Type} (S : MatrixBody.System d V J)

def scalar : Dove.System V J :=
  ⟨S.kind, S.residual, S.reward 0, S.reward_proj 0⟩

variable [Fintype V] [Fintype J] [DecidableEq V]

abbrev Name := S.scalar.Node ⊕ Fin d
abbrev PairIndex := S.scalar.Link ⊕ (Fin d × Bool)

def affine : Presentation S.Name S.scalar.Line S.PairIndex where
  reward := .inr 0
  linear l := (S.scalar.presentation.linear l).rename Sum.inl
  zero
    | .inl z => (.inl (S.scalar.presentation.zero z).1,
        (S.scalar.presentation.zero z).2.1, .inl (S.scalar.presentation.zero z).2.2)
    | .inr (j,false) => (.inl (S.scalar.port 0 false []), true, .inr j)
    | .inr (j,true) =>
        (.inl (S.scalar.port 0 false [Letter.pos (S.reward j) false]), true, .inr j)

variable {R : Type} [Ring R] [StarRing R] [Algebra ℚ R]

theorem scalar_model {X : S.Name → R} (h : S.affine.Models X) :
    S.scalar.presentation.Models (fun a => X (.inl a)) := by
  refine ⟨fun a => h.1 _, fun l => ?_, fun z => h.2.2 (.inl z)⟩
  have he := h.2.1 l
  exact (Linear.eval_rename _ X _).symm.trans he

theorem affine_below_one {X : S.Name → R} (h : S.affine.Models X) (j : Fin d) :
    X (.inl (S.scalar.port 0 false [])) * X (.inr j) = X (.inr j) :=
  inclusion_of_zero (h.2.2 (.inr (j,false)))

theorem affine_below_readout {X : S.Name → R} (h : S.affine.Models X) (j : Fin d) :
    X (.inl (S.scalar.port 0 false [Letter.pos (S.reward j) false])) * X (.inr j) =
      X (.inr j) :=
  inclusion_of_zero (h.2.2 (.inr (j,true)))

end Networks.MatrixBody.System
