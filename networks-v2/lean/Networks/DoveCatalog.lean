import Networks.DoveFamily

/-! A finite catalogue records every bounded-size joint question that admits
the same inconsistency comparisons on all assignments of a family. -/

noncomputable section

open scoped Matrix

namespace Networks.Dove.Family

open Capacity.Edge

variable {V I : Type} {n : I → ℕ}

private abbrev QuestionData (V : Type) (N : ℕ) :=
  Σ k : Fin (N + 1), V → Bool → Fin k.val → Prop

/-- A question with at most `N` outcomes, together with all specified
inconsistency comparisons and the existence of exact measurements. -/
def Question (F : Family V I n) (N : ℕ) : Type :=
  {q : QuestionData V N // ∀ i, ∃ J : Joint (Fin q.1.val) (n i),
    ∀ v b o, q.2 v b o → F.X i v * J.Y o = if b then 0 else J.Y o}

/-- The size of an admitted question. -/
def Question.size {F : Family V I n} {N : ℕ} (q : F.Question N) : ℕ :=
  q.val.1.val

/-- An admitted comparison between a binary occurrence and a joint outcome. -/
def Question.bad {F : Family V I n} {N : ℕ}
    (q : F.Question N) (v : V) (b : Bool) (o : Fin q.size) : Prop :=
  q.val.2 v b o

private theorem Question.hasJoint {F : Family V I n} {N : ℕ} (q : F.Question N) (i : I) :
    ∃ J : Joint (Fin q.size) (n i),
      ∀ v b o, q.bad v b o → F.X i v * J.Y o = if b then 0 else J.Y o :=
  q.property i

instance [Fintype V] (F : Family V I n) (N : ℕ) : Fintype (F.Question N) := by
  classical
  unfold Question
  infer_instance

/-- The outcomes in the catalogue are separate occurrences for each question. -/
def Outcome (F : Family V I n) (N : ℕ) : Type :=
  Σ q : F.Question N, Fin q.size

instance [Fintype V] (F : Family V I n) (N : ℕ) : Fintype (F.Outcome N) := by
  classical
  unfold Outcome
  infer_instance

variable (F : Family V I n) (N : ℕ)

/-- Interpret the catalogue as a context system with the named reward `r`. -/
def catalog (r : V) : Contexts V (F.Question N) (F.Outcome N) where
  reward := r
  context o := o.1
  inconsistent v b o := o.1.bad v b o.2

variable [Fintype V]

private theorem mem_fibre_iff (r : V) (c : F.Question N) (o : F.Outcome N) :
    o ∈ (F.catalog N r).fibre c ↔ o.1 = c := by
  classical
  change o ∈ Finset.univ.filter (fun a : F.Outcome N => a.1 = c) ↔ o.1 = c
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ o, h⟩⟩

/-- View the canonical labels of a question as its occurrences in the catalogue. -/
def fibreEquiv (r : V) (c : F.Question N) : Fin c.size ≃ ↥((F.catalog N r).fibre c) where
  toFun o := ⟨⟨c, o⟩, (F.mem_fibre_iff N r c ⟨c, o⟩).mpr rfl⟩
  invFun o := cast (congrArg (fun q : F.Question N => Fin q.size)
    ((F.mem_fibre_iff N r c o.val).mp o.property)) o.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨q, o⟩, ho⟩
    have hc : q = c := (F.mem_fibre_iff N r c ⟨q, o⟩).mp ho
    subst q
    rfl

private theorem matrix_isProjection {d : ℕ} {P : Mat d} (hP : Projection P) :
    IsProjection P := by
  refine ⟨?_, hP.idempotent⟩
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.selfAdjoint

private def pickJoint (i : I) (q : F.Question N) : Joint (Fin q.size) (n i) :=
  Classical.choose (q.hasJoint i)

omit [Fintype V] in
private theorem pickJoint_bad (i : I) (q : F.Question N)
    (v : V) (b : Bool) (o : Fin q.size) (h : q.bad v b o) :
    F.X i v * (F.pickJoint N i q).Y o =
      if b then 0 else (F.pickJoint N i q).Y o :=
  Classical.choose_spec (q.hasJoint i) v b o h

/-- Each assignment in the family extends to exact witnesses for the whole catalogue. -/
def exact (r : V) (i : I) : Contexts.ExactWitness (F.catalog N r) (n i) where
  X v := ⟨F.X i v, matrix_isProjection (F.proj i v)⟩
  Y o := ⟨(F.pickJoint N i o.1).Y o.2, matrix_isProjection ((F.pickJoint N i o.1).proj o.2)⟩
  joint_partition c := by
    let J (o : F.Outcome N) := (F.pickJoint N i o.1).Y o.2
    change (∑ o ∈ (F.catalog N r).fibre c, J o) = 1
    rw [← Finset.sum_coe_sort]
    exact ((F.fibreEquiv N r c).sum_comp (fun o => J o.val)).symm.trans
      (F.pickJoint N i c).sum
  joint_orthogonal a b hc hne := by
    rcases a with ⟨c, a⟩
    rcases b with ⟨c', b⟩
    change c = c' at hc
    subst c'
    exact (F.pickJoint N i c).orth a b (fun h => hne (by subst b; rfl))
  inconsistent_zero v b o h := by
    have hb := F.pickJoint_bad N i o.1 v b o.2 h
    cases b
    · change (1 - F.X i v) * (F.pickJoint N i o.1).Y o.2 = 0
      change F.X i v * (F.pickJoint N i o.1).Y o.2 = (F.pickJoint N i o.1).Y o.2 at hb
      rw [sub_mul, one_mul, hb, sub_self]
    · exact hb

@[simp] theorem exact_val (r : V) (i : I) (v : V) :
    ((F.exact N r i).X v).val = F.X i v := rfl

private def relabelJoint {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {d : ℕ}
    (e : Ω ≃ Ω') (J : Joint Ω d) : Joint Ω' d where
  Y o := J.Y (e.symm o)
  proj o := J.proj (e.symm o)
  sum := (e.symm.sum_comp J.Y).trans J.sum
  orth a b h := J.orth (e.symm a) (e.symm b) (fun hab => h (e.symm.injective hab))

/-- Every admissible finite question occurs in the catalogue with the prescribed
comparisons, up to a bijective relabeling of outcomes. -/
theorem admit_question (r : V) {Ω : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (bad : V → Bool → Ω → Prop)
    (hbad : ∀ i, ∃ J : Joint Ω (n i),
      ∀ v b o, bad v b o → F.X i v * J.Y o = if b then 0 else J.Y o) :
    ∃ c : F.Question N, ∃ e : Ω ≃ ↥((F.catalog N r).fibre c),
      ∀ v b o, bad v b o → (F.catalog N r).inconsistent v b (e o).val := by
  let k : Fin (N + 1) := ⟨Fintype.card Ω, Nat.lt_succ_of_le h⟩
  let e : Ω ≃ Fin k.val := Fintype.equivFin Ω
  let c : F.Question N :=
    ⟨⟨k, fun v b o => bad v b (e.symm o)⟩, by
      intro i
      obtain ⟨J, hJ⟩ := hbad i
      exact ⟨relabelJoint e J, fun v b o ho => hJ v b (e.symm o) ho⟩⟩
  refine ⟨c, e.trans (F.fibreEquiv N r c), fun v b o ho => ?_⟩
  change bad v b (e.symm (e o))
  simpa only [Equiv.symm_apply_apply] using ho

#print axioms exact
#print axioms admit_question

end Networks.Dove.Family
