import Networks.DoveCatalog

/-! A catalogue of exact joint measurements with approximate comparisons
to named binary projections. -/

noncomputable section

open scoped Matrix

namespace Networks.Dove

/-- A family with a nonnegative squared normalized error budget at each index. -/
structure SoftFamily (V I : Type) (n : I → ℕ) extends Family V I n where
  tol : I → ℝ
  nonneg : ∀ i, 0 ≤ tol i

namespace SoftFamily

open Capacity.Edge Expansion.Projection

variable {V I : Type} {n : I → ℕ}

private abbrev QuestionData (V : Type) (N : ℕ) :=
  Σ k : Fin (N + 1), V → Bool → Fin k.val → Prop

/-- A question with at most `N` outcomes, together with all specified
inconsistency comparisons and an exact measurement meeting their error budgets. -/
def Question (F : SoftFamily V I n) (N : ℕ) : Type :=
  {q : QuestionData V N // ∀ i, ∃ J : Joint (Fin q.1.val) (n i),
    ∀ v b o, q.2 v b o →
      sqNorm (F.X i v * J.Y o - (if b then 0 else J.Y o)) ≤ F.tol i}

/-- The size of an admitted question. -/
def Question.size {F : SoftFamily V I n} {N : ℕ} (q : F.Question N) : ℕ :=
  q.val.1.val

/-- An admitted comparison between a binary occurrence and a joint outcome. -/
def Question.bad {F : SoftFamily V I n} {N : ℕ}
    (q : F.Question N) (v : V) (b : Bool) (o : Fin q.size) : Prop :=
  q.val.2 v b o

private theorem Question.hasJoint {F : SoftFamily V I n} {N : ℕ} (q : F.Question N) (i : I) :
    ∃ J : Joint (Fin q.size) (n i),
      ∀ v b o, q.bad v b o →
        sqNorm (F.X i v * J.Y o - (if b then 0 else J.Y o)) ≤ F.tol i :=
  q.property i

instance [Fintype V] (F : SoftFamily V I n) (N : ℕ) : Fintype (F.Question N) := by
  classical
  unfold Question
  infer_instance

/-- The outcomes in the catalogue are separate occurrences for each question. -/
def Outcome (F : SoftFamily V I n) (N : ℕ) : Type :=
  Σ q : F.Question N, Fin q.size

instance [Fintype V] (F : SoftFamily V I n) (N : ℕ) : Fintype (F.Outcome N) := by
  classical
  unfold Outcome
  infer_instance

variable (F : SoftFamily V I n) (N : ℕ)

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
    sqNorm (F.X i v * (F.pickJoint N i q).Y o -
      (if b then 0 else (F.pickJoint N i q).Y o)) ≤ F.tol i :=
  Classical.choose_spec (q.hasJoint i) v b o h

private def binaryProjections (i : I) (v : V) : Assignment (Fin (n i)) :=
  ⟨F.X i v, matrix_isProjection (F.proj i v)⟩

/-- Assign the binary projections and pick a joint measurement for each question. -/
def assignment (_r : V) (i : I) : Contexts.Occ V (F.Outcome N) → Assignment (Fin (n i))
  | .inl (v, b) => Contexts.binaryAssignment (F.binaryProjections i) v b
  | .inr o =>
    ⟨(F.pickJoint N i o.1).Y o.2, matrix_isProjection ((F.pickJoint N i o.1).proj o.2)⟩

omit [Fintype V] in
@[simp] theorem assignment_val (r : V) (i : I) (v : V) :
    (F.assignment N r i (.inl (v, true))).val = F.X i v := rfl

theorem assignment_partition (r : V) (i : I) (q : V ⊕ F.Question N) :
    (∑ o ∈ (F.catalog N r).test.occurrences q, (F.assignment N r i o).val) = 1 := by
  cases q with
  | inl v =>
    rw [(F.catalog N r).binary_sum]
    change F.X i v + (1 - F.X i v) = 1
    abel
  | inr c =>
    rw [(F.catalog N r).joint_sum]
    let J (o : F.Outcome N) := (F.pickJoint N i o.1).Y o.2
    change (∑ o ∈ (F.catalog N r).fibre c, J o) = 1
    rw [← Finset.sum_coe_sort]
    exact ((F.fibreEquiv N r c).sum_comp (fun o => J o.val)).symm.trans
      (F.pickJoint N i c).sum

omit [Fintype V] in
theorem assignment_within (r : V) (i : I) (a b : Contexts.Occ V (F.Outcome N))
    (he : (F.catalog N r).question a = (F.catalog N r).question b) (hne : a ≠ b) :
    (F.assignment N r i a).val * (F.assignment N r i b).val = 0 := by
  rcases a with ⟨v, t⟩ | a <;> rcases b with ⟨w, s⟩ | b
  · have hv : v = w := Sum.inl.inj he
    subst w
    cases t <;> cases s
    · exact (hne rfl).elim
    · change (1 - F.X i v) * F.X i v = 0
      rw [sub_mul, one_mul, (F.proj i v).idempotent, sub_self]
    · change F.X i v * (1 - F.X i v) = 0
      rw [mul_sub, mul_one, (F.proj i v).idempotent, sub_self]
    · exact (hne rfl).elim
  · simp [Contexts.question] at he
  · simp [Contexts.question] at he
  · have hc : a.1 = b.1 := Sum.inr.inj he
    rcases a with ⟨c, a⟩
    rcases b with ⟨c', b⟩
    change c = c' at hc
    subst c'
    exact (F.pickJoint N i c).orth a b (fun h => hne (by subst b; rfl))

private theorem sqNorm_zero {d : ℕ} : sqNorm (0 : Mat d) = 0 := by
  simp [sqNorm, tau]

private theorem sqNorm_neg {d : ℕ} (X : Mat d) : sqNorm (-X) = sqNorm X := by
  unfold sqNorm
  rw [Matrix.transpose_neg, neg_mul_neg]

omit [Fintype V] in
private theorem assignment_comparison (r : V) (i : I) (v : V) (b : Bool) (o : F.Outcome N)
    (h : (F.catalog N r).inconsistent v b o) :
    sqNorm ((F.assignment N r i (.inl (v, b))).val *
      (F.assignment N r i (.inr o)).val) ≤ F.tol i := by
  let Y := (F.pickJoint N i o.1).Y o.2
  have hb := F.pickJoint_bad N i o.1 v b o.2 h
  cases b
  · change sqNorm ((1 - F.X i v) * Y) ≤ F.tol i
    change sqNorm (F.X i v * Y - Y) ≤ F.tol i at hb
    rw [sub_mul, one_mul, ← neg_sub, sqNorm_neg]
    exact hb
  · change sqNorm (F.X i v * Y) ≤ F.tol i
    change sqNorm (F.X i v * Y - 0) ≤ F.tol i at hb
    simpa only [sub_zero] using hb

private theorem forbidden_bound (r : V) (i : I) (e : Contexts.Occ V (F.Outcome N) ×
    Contexts.Occ V (F.Outcome N)) (he : e ∈ (F.catalog N r).test.forbidden) :
    overlap (F.assignment N r i e.1) (F.assignment N r i e.2) ≤ F.tol i := by
  obtain ⟨a, b⟩ := e
  obtain ⟨hne, h | h⟩ := ((F.catalog N r).mem_forbidden a b).mp he
  all_goals rw [overlap_eq]
  · rw [F.assignment_within N r i a b h hne, sqNorm_zero]
    exact F.nonneg i
  · rcases a with ⟨v, t⟩ | a <;> rcases b with ⟨w, s⟩ | b
    · exact h.elim
    · exact F.assignment_comparison N r i v t b h
    · exact h.elim
    · exact h.elim

/-- Each forbidden pair costs at most the comparison budget, and each
partition is exact. -/
theorem assignment_defect (r : V) (i : I) :
    (F.catalog N r).test.defect (F.assignment N r i) ≤
      ((F.catalog N r).test.forbidden.card : ℝ) * F.tol i := by
  unfold Graph.QuestionTest.defect
  simp only [F.assignment_partition, sub_self, sqNorm_zero, Finset.sum_const_zero, zero_add]
  calc
    _ ≤ ∑ _e ∈ (F.catalog N r).test.forbidden, F.tol i :=
      Finset.sum_le_sum fun e he => F.forbidden_bound N r i e he
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private def relabelJoint {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {d : ℕ}
    (e : Ω ≃ Ω') (J : Joint Ω d) : Joint Ω' d where
  Y o := J.Y (e.symm o)
  proj o := J.proj (e.symm o)
  sum := (e.symm.sum_comp J.Y).trans J.sum
  orth a b h := J.orth (e.symm a) (e.symm b) (fun hab => h (e.symm.injective hab))

/-- Admit a question with comparisons at the specified tolerance. -/
theorem admit_soft (r : V) {Ω : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (bad : V → Bool → Ω → Prop)
    (hbad : ∀ i, ∃ J : Joint Ω (n i),
      ∀ v b o, bad v b o →
        sqNorm (F.X i v * J.Y o - (if b then 0 else J.Y o)) ≤ F.tol i) :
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

/-- Exact comparisons also qualify for the same catalogue. -/
theorem admit_question (r : V) {Ω : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (bad : V → Bool → Ω → Prop)
    (hbad : ∀ i, ∃ J : Joint Ω (n i),
      ∀ v b o, bad v b o → F.X i v * J.Y o = if b then 0 else J.Y o) :
    ∃ c : F.Question N, ∃ e : Ω ≃ ↥((F.catalog N r).fibre c),
      ∀ v b o, bad v b o → (F.catalog N r).inconsistent v b (e o).val := by
  refine F.admit_soft N r h bad (fun i => ?_)
  obtain ⟨J, hJ⟩ := hbad i
  refine ⟨J, fun v b o hb => ?_⟩
  rw [hJ v b o hb, sub_self, sqNorm_zero]
  exact F.nonneg i

#print axioms assignment_defect
#print axioms admit_soft
#print axioms admit_question

end SoftFamily
end Networks.Dove
