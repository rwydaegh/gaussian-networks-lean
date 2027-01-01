import Networks.DoveRows
import Networks.DoveAssembly
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Read the finite affine and zero-product tests as a three-corner word table. -/

namespace Networks.Dove.System

noncomputable section

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
variable (S : System V J)

/-- Every presented projection model supplies the finite word tests needed
for reconstruction in the first corner. Untested words reuse the empty word. -/
theorem read_presentation {I : Type} {n : I → ℕ} (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (X : S.Node → BoundedFamily n)
    (hX : ∀ a i, Capacity.Edge.IsProjection ((X a).atIndex i))
    (h : S.presentation.Models (fun a => quotientMap ε hε (X a))) :
    Nonempty (TestedWords S ε hε (X S.presentation.reward)) := by
  classical
  let R := ErrorQuotient n ε hε
  let Y : S.Node → R := fun a => quotientMap ε hε (X a)
  have hm : S.Rows Y := (S.presentation_models_iff Y).mp h
  let e (i : Fin 3) : R := Y (S.base i)
  have hpartition (p : Fin 3) :
      e (leftIndex p) + e (rightIndex p) + e (outsideIndex p) = 1 := by
    calc
      _ = e 0 + e 1 + e 2 := by
        fin_cases p
        · rfl
        · change e 1 + e 2 + e 0 = e 0 + e 1 + e 2
          abel
        · change e 0 + e 2 + e 1 = e 0 + e 1 + e 2
          abel
      _ = 1 := hm.partition
  let listedPair (p : Fin 3) (w : ↥S.words) : Pair (e (leftIndex p)) (e (rightIndex p)) :=
    { P := Y (S.port p false w.val)
      W := Y (S.port p true w.val)
      pe := hm.proj _
      pf := hm.proj _
      pP := hm.proj _
      pW := hm.proj _
      orthogonal := hm.orthogonal p
      supportP := supported_of_partition (hpartition p) (hm.outside p false _ w.property)
      supportW := supported_of_partition (hpartition p) (hm.outside p true _ w.property)
      affine := hm.pair p _ w.property }
  let pair (p : Fin 3) (w : Word V) : Pair (e (leftIndex p)) (e (rightIndex p)) :=
    listedPair p (S.listed w)
  have hpair (p : Fin 3) (w : Word V) : pair p (S.listed w).val = pair p w :=
    congrArg (listedPair p) (Subtype.ext (S.listed_of_mem (S.listed w).property))
  have hP (p : Fin 3) (w : Word V) (hw : w ∈ S.words) :
      (pair p w).P = Y (S.port p false w) :=
    congrArg (fun u => Y (S.port p false u)) (S.listed_of_mem hw)
  have hT (p : Fin 3) (w : Word V) (hw : w ∈ S.words) :
      (pair p w).T = S.block Y p w := by
    change 2 * (pair p w).P - (e (leftIndex p) + e (rightIndex p)) = _
    rw [hP p w hw]
    rfl
  let row (t : ↥S.triples) :
      ProductRow (pair 0 t.val.1) (pair 1 t.val.2.1) (pair 2 t.val.2.2) :=
    { P := Y (S.tri t)
      projection := hm.proj _
      affine := by
        obtain ⟨ha, hb, hc⟩ := S.triple_words t.property
        have h12 := congrArg₂ (· + ·)
          (congrArg (fun x : R => 1 + x) (hT 0 _ ha)) (hT 1 _ hb)
        exact (congrArg₂ (· + ·) h12 (hT 2 _ hc)).trans (hm.triangle t) }
  let W : Words (Word V) (e 0) (e 1) (e 2) :=
    { identity := []
      p12 := pair 0
      p23 := pair 1
      p13 := pair 2
      rightIdentity := fun w => by
        let t : ↥S.triples :=
          ⟨((S.listed w).val, [], (S.listed w).val), S.right_identity_triple (S.listed w).property⟩
        have hrow := row t
        change ProductRow (pair 0 (S.listed w).val) (pair 1 []) (pair 2 (S.listed w).val) at hrow
        simp only [hpair] at hrow
        exact hrow
      leftIdentity := fun w => by
        let t : ↥S.triples :=
          ⟨([], (S.listed w).val, (S.listed w).val), S.left_identity_triple (S.listed w).property⟩
        have hrow := row t
        change ProductRow (pair 0 []) (pair 1 (S.listed w).val) (pair 2 (S.listed w).val) at hrow
        simp only [hpair] at hrow
        exact hrow }
  refine ⟨{
    E := X (S.base 0)
    first := hX (S.base 0)
    f := e 1
    g := e 2
    W := W
    empty := rfl
    triangle := fun t ht => ⟨row ⟨t, ht⟩⟩
    affine := ?_
    incl₁ := ?_
    incl₂ := ?_
  }⟩
  · intro j
    refine (Affine.algebraEval_congr _ (fun t ht => ?_)).trans (hm.affine j)
    exact hT 0 t.2 (S.prefix_mem_words ht List.prefix_rfl)
  · change (pair 0 []).P * Y S.bonus = Y S.bonus
    rw [hP 0 [] S.nil_mem_words]
    exact inclusion_of_zero hm.below_one
  · change (pair 0 [Letter.pos S.reward false]).P * Y S.bonus = Y S.bonus
    rw [hP 0 _ (S.singleton_mem_words _)]
    exact inclusion_of_zero hm.below_readout

end

end Networks.Dove.System
