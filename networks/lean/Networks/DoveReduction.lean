import Networks.DoveRead
import Networks.DoveWrite
import Networks.DoveCost

/-! A finite affine projection presentation with the original quadratic
price property, up to a change in constant and a factor three in the value. -/

namespace Networks.Dove

noncomputable section

open Capacity.Edge Expansion.Projection

namespace Presentation

variable {A L Z : Type} (P : Presentation A L Z)

/-- Every tolerance is met by a finite-dimensional exact model. -/
def Approaches (u : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, 0 < d ∧ ∃ X : A → Mat d, P.Models X ∧ |tau (X P.reward) - u| < δ

theorem map_models {R T : Type}
    [Ring R] [Algebra ℚ R] [StarRing R] [Ring T] [Algebra ℚ T] [StarRing T]
    (f : R →⋆ₐ[ℚ] T) {X : A → R} (h : P.Models X) :
    P.Models (fun a => f (X a)) := by
  obtain ⟨hp, hl, hz⟩ := h
  refine ⟨fun a => ⟨?_, ?_⟩, fun l => ?_, fun z => ?_⟩
  · rw [← map_star, (hp a).selfAdjoint]
  · rw [← map_mul, (hp a).idempotent]
  · have he (p : Linear A) : f (p.eval X) = p.eval (fun a => f (X a)) := by
      induction p <;> simp only [Linear.eval, map_zero, map_one, map_add, map_sub,
        map_mul, map_natCast, map_smul, *]
    rw [← he, hl, map_zero]
  · have h := congrArg f (hz z)
    cases he : (P.zero z).2.1 <;> simpa [he] using h

/-- Move a model to the canonical finite coordinate type without changing
the normalized reward. -/
theorem reindex_model {ι : Type} [Fintype ι] [DecidableEq ι] (X : A → Matrix ι ι ℝ)
    (h : P.Models X) :
    ∃ Y : A → Mat (Fintype.card ι), P.Models Y ∧ tau (Y P.reward) = tau (X P.reward) := by
  let e := Fintype.equivFin ι
  let f := (Matrix.reindexStarAlgEquiv ℚ ℝ e).toStarAlgHom
  refine ⟨fun a => f (X a), P.map_models f h, ?_⟩
  unfold tau
  rw [Fintype.card_fin]
  congr 1
  exact Equiv.sum_comp e.symm (fun i => (X P.reward) i i)

end Presentation

namespace System

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
variable (S : System V J)

/-- The simultaneous quotient of all trials gives one uniform price for
the finite affine presentation. -/
theorem presentation_sound {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) :
    ∃ C : ℝ, 0 ≤ C ∧ S.presentation.Sound (v/3) C := by
  let P := S.presentation
  let X := graphRep (n := Trial.dim) (fun t : Trial S.Node => t.assign)
  have hp (a : S.Node) (i : Trial S.Node) : IsProjection ((X a).atIndex i) :=
    (i.assign a).property
  obtain ⟨T⟩ := S.read_presentation P.scale P.scale_nonneg X hp P.models_all
  obtain ⟨M⟩ := T.reconstruct
  obtain ⟨C, hC, h⟩ := M.trace_bound hv hs (hp P.reward)
  refine ⟨C, hC, fun d hd F => ?_⟩
  have ht := h (⟨d,hd,F⟩ : Trial S.Node)
  change (F P.reward).val.trace ≤ v / 3 * (d : ℝ) +
    C * (Real.sqrt d * Real.sqrt (P.defect F)) ^ 2 at ht
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (P.defect_nonneg F)] at ht
  change (F P.reward).val.trace / (Fintype.card (Fin d) : ℝ) ≤ v / 3 + C * P.defect F
  rw [Fintype.card_fin, div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]
  linarith only [ht]

theorem presentation_approaches {v : ℝ} (ha : S.Approaches v) :
    S.presentation.Approaches (v/3) := by
  intro δ hδ
  obtain ⟨n, hn, X, hx, hr, hclose⟩ := ha (3 * δ) (by positivity)
  obtain ⟨U, L, ht⟩ := S.exists_complete_lift hn X hx hr
  obtain ⟨Y, hy, he⟩ := S.write_presentation L
  obtain ⟨Z, hz, he'⟩ := S.presentation.reindex_model Y hy
  refine ⟨_, ?_, Z, hz, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    positivity
  · rw [he', he, ht, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hclose]

/-- Reduction to explicitly indexed rational affine rows and zero products. -/
theorem stable_presentation {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v) (ha : S.Approaches v) :
    ∃ K : ℝ, 0 ≤ K ∧ S.presentation.Sound (v/3) K ∧ S.presentation.Approaches (v/3) := by
  obtain ⟨K, hK, hs'⟩ := S.presentation_sound hv hs
  exact ⟨K, hK, hs', S.presentation_approaches ha⟩

#print axioms stable_presentation

end System
end
end Networks.Dove
