import Networks.DoveReduction
import Networks.DoveJoint

/-! Interface between finite projection presentations and graph questions.
The extension witness and the equation checks refer to the same fixed set
of questions. -/

namespace Networks.Dove

noncomputable section

open Capacity.Edge Expansion.Projection

namespace Contexts

variable {V C O : Type} [Fintype V] [Fintype C] [Fintype O]
variable (D : Contexts V C O)

/-- One occurrence family for all assignment trials in positive dimension. -/
abbrev trials (_D : Contexts V C O) (i : Trial (Occ V O)) := i.assign

/-- A joint question witnesses a zero product. Every outcome rules out at
least one of the two indicated binary answers. -/
def Separates (a : V) (flip : Bool) (b : V) : Prop :=
  ∃ c : C, ∀ o ∈ D.fibre c, D.inconsistent a (!flip) o ∨ D.inconsistent b true o

variable {I : Type} {n : I → ℕ} (F : ∀ i, Occ V O → Assignment (Fin (n i)))

theorem separated_zero {a b : V} {flip : Bool} (h : D.Separates a flip b) :
    (if flip then 1 - D.quotientPositive F a else D.quotientPositive F a) *
      D.quotientPositive F b = 0 := by
  obtain ⟨c, hc⟩ := h
  have he : (if flip then 1 - D.quotientPositive F a else D.quotientPositive F a) =
      graphProjection D.test F (.inl (a,!flip)) := by
    cases flip
    · rfl
    · exact sub_eq_iff_eq_add'.mpr (D.binary F a).symm
  rw [he, ← mul_one (graphProjection D.test F (.inl (a,!flip))), ← D.joint F c,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro o ho
  rcases hc o ho with ha | hb
  · rw [D.inconsistent_zero F a (!flip) o ha, zero_mul]
  · have hs := congrArg star (D.inconsistent_zero F b true o hb)
    simp only [star_mul, graphProjection_star, star_zero] at hs
    rw [mul_assoc, quotientPositive, hs, mul_zero]

end Contexts

variable {A L Z V C O : Type} [Fintype V] [Fintype C] [Fintype O]

/-- The lower half of an implementation may increase dimension while
preserving the chosen normalized rank. -/
def Presentation.Extends (P : Presentation A L Z) (D : Contexts V C O) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ X : A → Mat d, P.Models X →
    ∃ m : ℕ, 0 < m ∧ ∃ W : Contexts.ExactWitness D m, rank (W.X D.reward) = tau (X P.reward)

theorem Presentation.Extends.approaches {P : Presentation A L Z} {D : Contexts V C O}
    (lift : P.Extends D) {u : ℝ} (ha : P.Approaches u) : D.test.ExactApproaches u := by
  apply D.exactApproaches_of_witnesses
  intro δ hδ
  obtain ⟨d, hd, X, hx, ht⟩ := ha δ hδ
  obtain ⟨m, hm, W, hw⟩ := lift d hd X hx
  exact ⟨m, hm, W, by rw [hw]; exact ht⟩

namespace System

variable {U J : Type} [Fintype U] [Fintype J] [DecidableEq U]
variable (S : System U J)

/-- The upper half needs only the indicated affine and zero-product equations
in the graph quotient. There is no quantitative assumption on their price. -/
theorem question_sound (D : Contexts V C O) (name : S.Node → V)
    (reward : name S.presentation.reward = D.reward)
    (rows : ∀ l, (S.presentation.linear l).eval
      (fun a => D.quotientPositive D.trials (name a)) = 0)
    (pairs : ∀ z, D.Separates (name (S.presentation.zero z).1)
      (S.presentation.zero z).2.1 (name (S.presentation.zero z).2.2))
    {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) :
    ∃ K : ℝ, 0 ≤ K ∧ D.test.Sound (v/3) K := by
  let X (a : S.Node) := graphRep (n := Trial.dim) D.trials (.inl (name a,true))
  have hp (a : S.Node) (i : Trial (Contexts.Occ V O)) :
      IsProjection ((X a).atIndex i) := (i.assign _).property
  have hm : S.presentation.Models (fun a => D.quotientPositive D.trials (name a)) :=
    ⟨fun _ => ⟨graphProjection_star _ _ _, graphProjection_mul_self _ _ _⟩, rows,
      fun z => D.separated_zero D.trials (pairs z)⟩
  have h := S.read_presentation (AllScale D.test) (AllScale.nonneg D.test) X hp hm
  have he : X S.presentation.reward = AllRep D.test := by
    dsimp only [X]
    rw [reward]
    rfl
  rw [he] at h
  exact sound_of_testedWords D.test hv hs (Classical.choice h)

end System

end
end Networks.Dove
