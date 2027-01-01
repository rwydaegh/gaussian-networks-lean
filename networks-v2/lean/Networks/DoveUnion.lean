import Networks.DoveFamily

/-! A simultaneous measurement of mutually orthogonal projections and their sum. -/

namespace Networks.Dove

noncomputable section

/-- Adjoin the complement of the sum as the unused outcome of the joint measurement. -/
theorem joint_union {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
    (X : T → Mat n) (hp : ∀ t, Projection (X t))
    (ho : ∀ t u, t ≠ u → X t * X u = 0) :
    ∃ J : Joint (Option T) n, ∀ b : Option T,
      Reads J (b.elim (∑ t, X t) X) (fun o => match b with
        | none => o.isSome
        | some t => decide (o = some t)) := by
  let S := ∑ t, X t
  have hleft (u : T) : S * X u = X u := by
    change (∑ t, X t) * X u = X u
    rw [Finset.sum_mul, Finset.sum_eq_single u]
    · exact (hp u).idempotent
    · intro t _ h
      exact ho t u h
    · simp
  have hright (t : T) : X t * S = X t := by
    change X t * (∑ u, X u) = X t
    rw [Finset.mul_sum, Finset.sum_eq_single t]
    · exact (hp t).idempotent
    · intro u _ h
      exact ho t u h.symm
    · simp
  have hSstar : star S = S := by
    simp only [S, star_sum, fun t => (hp t).selfAdjoint]
  have hSq : S * S = S := by
    change S * (∑ t, X t) = S
    rw [Finset.mul_sum]
    simp only [hleft]
    rfl
  have hcomp : Projection (1 - S) := by
    constructor
    · rw [star_sub, star_one, hSstar]
    · rw [sub_mul, one_mul, mul_sub, mul_one, hSq, sub_self, sub_zero]
  let J : Joint (Option T) n := {
    Y := fun o => o.elim (1 - S) X
    proj := fun o => o.casesOn hcomp hp
    sum := by
      rw [Fintype.sum_option]
      change (1 - S) + S = 1
      exact sub_add_cancel _ _
    orth := by
      intro a b h
      cases a with
      | none =>
        cases b with
        | none => exact (h rfl).elim
        | some u =>
          change (1 - S) * X u = 0
          rw [sub_mul, one_mul, hleft, sub_self]
      | some t =>
        cases b with
        | none =>
          change X t * (1 - S) = 0
          rw [mul_sub, mul_one, hright, sub_self]
        | some u =>
          exact ho t u (fun htu => h (congrArg some htu)) }
  refine ⟨J, ?_⟩
  intro b o
  cases b with
  | none =>
    cases o with
    | none =>
      change S * (1 - S) = 0
      rw [mul_sub, mul_one, hSq, sub_self]
    | some u => exact hleft u
  | some t =>
    cases o with
    | none =>
      change X t * (1 - S) = 0
      rw [mul_sub, mul_one, hright, sub_self]
    | some u =>
      by_cases h : u = t
      · subst u
        simpa [J] using (hp t).idempotent
      · simpa [J, h] using ho t u (fun htu => h htu.symm)

/-- Exactly one singleton bit is true on a named outcome, and none on the complement. -/
theorem union_count {T : Type} [Fintype T] [DecidableEq T] (o : Option T) :
    (∑ t : T, if decide (o = some t) then (1 : ℕ) else 0) = if o.isSome then 1 else 0 := by
  cases o <;> simp

end

end Networks.Dove
