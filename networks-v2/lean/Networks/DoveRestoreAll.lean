import Networks.DoveMulti
import Networks.DoveWeighted
import Networks.DoveAssembly
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Read the finite affine and zero-product tests as a three-corner word table. -/

namespace Networks.Dove.System

noncomputable section

variable {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
variable (S : System V J)

/-- Keep the identities for all ports, so every readout can refer to the same table. -/
theorem read_all_ports {I : Type} {n : I → ℕ} (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (X : S.Node → BoundedFamily n)
    (hX : ∀ a i, Capacity.Edge.IsProjection ((X a).atIndex i))
    (h : S.presentation.Models (fun a => quotientMap ε hε (X a))) :
    ∃ T : TestedWords S ε hε (X S.presentation.reward),
      ∀ w ∈ S.words, (T.W.p12 w).P = quotientMap ε hε (X (S.port 0 false w)) := by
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
  }, fun w hw => hP 0 w hw⟩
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

namespace Networks.MatrixBody.System

open Networks.Dove Capacity.Edge

noncomputable section

variable {V J I : Type} {n : I → ℕ} {d : ℕ} [NeZero d] [Fintype V] [Fintype J] [DecidableEq V]
variable (S : MatrixBody.System d V J) {ε : I → ℝ} {hε : ∀ i, 0 ≤ ε i} {B : BoundedFamily n}

def focus (j : Fin d) : Dove.System V J :=
  ⟨S.kind, S.residual, S.reward j, S.reward_proj j⟩

/-- All readouts use the same orthogonal representatives, including every
generator of an involution. -/
theorem restore_all (T : TestedWords S.scalar ε hε B) :
    ∃ U : V → Bool → BoundedFamily T.dim,
      (∀ i, S.Valid (fun v => (decodedFamily S.kind U v).atIndex i)) ∧
      (∀ j, quotientMap ε hε ((S.residual j).familyEval (decodedFamily S.kind U)) = 0) ∧
      ∀ j, 2 * quotientMap ε hε (extendFamily T.coord (decodedFamily S.kind U (S.reward j))) =
        quotientMap ε hε T.E + T.W.U [Letter.pos (S.reward j) false] := by
  obtain ⟨Y, hY, h₁, hstar, hprod, hrow⟩ := T.smaller_words
  have inv (v : V) (b : Bool) (hp : S.kind v = .proj ∧ b = false) :
      Y [Letter.pos v b] * Y [Letter.pos v b] = 1 := by
    rcases hp with ⟨hp, rfl⟩
    exact (hprod _ (S.scalar.involution_triple v hp)).trans h₁
  choose U hu ho hi using fun v b => restore_orthogonal ε hε
    (Y [Letter.pos v b]) (hstar _) (S.kind v = .proj ∧ b = false) (inv v b)
  have hword := S.scalar.quotient_word_eq_starEval Y (fun v b => quotientMap ε hε (U v b))
    h₁ (fun v b => (hu v b).symm) (by intro v b; rw [hu, hstar]) hprod
  refine ⟨U, ?_, fun j => S.scalar.quotientMap_residual_eq_zero ε hε U Y hword j (hrow j), ?_⟩
  · intro i
    simp only [decodedFamily_atIndex]
    exact S.scalar.valid_decode (fun v b => ho v b i) (fun v hp => hi v false ⟨hp, rfl⟩ i)
  · intro j
    have h := congrArg T.φ ((S.focus j).quotientMap_decode_reward ε hε U)
    rw [two_mul, map_add, map_add, T.φ_one, hu, hY, ← two_mul] at h
    exact h

/-- Uniform recovery of a common tuple with a separate readout Gram
comparison for each coordinate. -/
theorem affine_trace_bound {K : Set (Fin d → ℝ)} (hs : S.PositiveStable K)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i) (Y : S.Name → BoundedFamily n)
    (hp : ∀ a i, IsProjection ((Y a).atIndex i))
    (hm : S.affine.Models (fun a => quotientMap ε hε (Y a))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (s : Fin d → ℝ) (H : ℝ), (∀ j, 0 ≤ s j) → 0 ≤ H →
      H ≤ ∑ j, s j → (∀ x ∈ K, ∑ j, s j * x j ≤ H) →
      ∑ j, s j * ((Y (.inr j)).atIndex i).trace ≤
        H / 3 * n i + C * (∑ j, s j) * (ε i)^2 := by
  obtain ⟨T, ht⟩ := S.scalar.read_all_ports ε hε (fun a => Y (.inl a))
    (fun a => hp (.inl a)) (S.scalar_model hm)
  obtain ⟨U, hvalid, hzero, hsign⟩ := S.restore_all T
  let X := decodedFamily S.kind U
  let M (j : Fin d) : Reconstruction (S.focus j) ε hε (Y (.inr j)) (Word V) := {
    E := T.E
    first := T.first
    f := T.f
    g := T.g
    words := T.W
    r := [Letter.pos (S.reward j) false]
    incl₁ := by
      rw [T.empty, ht [] S.scalar.nil_mem_words]
      exact S.affine_below_one hm j
    incl₂ := by
      rw [ht _ (S.scalar.singleton_mem_words _)]
      exact S.affine_below_readout hm j
    d := T.dim
    dim := fun i => (T.coord i).trace_range
    X := fun i v => (X v).atIndex i
    valid := hvalid
    residual := fun l => (S.residual l).familyEval X
    eval := fun l i => Expr.familyEval_atIndex X (S.residual l) i
    zero := hzero
    R := extendFamily T.coord (X (S.reward j))
    proj := fun i => (T.coord i).extend_projection ((S.focus j).reward_projection (hvalid i))
    trace := extendFamily_trace T.coord (X (S.reward j))
    sign := hsign j
  }
  exact S.weighted_rank_bound hs n T.dim ε (fun i v => (X v).atIndex i) hvalid
    (fun i j => ((Y (.inr j)).atIndex i).trace) (M 0).dimension_bound
    (M 0).defect_bound (fun j => (M j).reward_bound (hp (.inr j)))

#print axioms affine_trace_bound

end
end Networks.MatrixBody.System
