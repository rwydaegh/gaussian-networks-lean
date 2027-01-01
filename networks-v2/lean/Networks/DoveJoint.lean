import Networks.DoveContexts
import Networks.DoveSigned

/-! Read the simultaneous Boolean questions of a graph test in its error quotient. -/

namespace Networks.Dove.Contexts

open Networks.Graph Expansion.Projection
open scoped BigOperators

noncomputable section

variable {V C O : Type} [Fintype V] [Fintype C] [Fintype O]
variable (D : Contexts V C O)
variable {I : Type} {n : I → ℕ} (F : ∀ i, Occ V O → Assignment (Fin (n i)))

/-- The error quotient associated to the graph test and the supplied family of assignments. -/
abbrev QuotientRing := ErrorQuotient n (graphScale D.test F) (graphScale_nonneg D.test F)

/-- The class of the affirmative occurrence of a named binary projection. -/
abbrev quotientPositive (v : V) : D.QuotientRing F :=
  graphProjection D.test F (.inl (v, true))

/-- The class of the sign involution associated to a named binary projection. -/
abbrev quotientSign (v : V) : D.QuotientRing F :=
  2 * D.quotientPositive F v - 1

theorem quotientSign_star (v : V) :
    star (D.quotientSign F v) = D.quotientSign F v := by
  simp [quotientSign, two_mul, star_sub]

theorem quotientSign_mul_self (v : V) : D.quotientSign F v * D.quotientSign F v = 1 := by
  simp only [quotientSign, two_mul, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add,
    graphProjection_mul_self]
  abel

private theorem fibre_partition (c : C) :
    (∑ o : ↥(D.fibre c), graphProjection D.test F (.inr o.val)) = 1 := by
  exact ((D.fibre c).sum_coe_sort (fun o => graphProjection D.test F (.inr o))).trans
    (D.joint F c)

/-- Select the named binary coordinates to read from a quotient question.
The coordinate map may repeat a variable. Each selected coordinate must have
a forbidden comparison between the joint outcome and its opposite binary bit. -/
def quotientJoint (c : C) {A : Type*} (coord : A → V)
    (bit : ↥(D.fibre c) → A → Bool)
    (hbad : ∀ o i, D.inconsistent (coord i) (!(bit o i)) o.val) :
    JointContext (D.QuotientRing F) ↥(D.fibre c) A where
  outcome o := graphProjection D.test F (.inr o.val)
  positive i := D.quotientPositive F (coord i)
  negative i := graphProjection D.test F (.inl (coord i, false))
  bit := bit
  sum_outcome := D.fibre_partition F c
  binary_sum i := D.binary F (coord i)
  forbidden o i := by
    have hz := D.inconsistent_zero F (coord i) (!(bit o i)) o.val (hbad o i)
    cases hb : bit o i <;> simpa [hb] using hz

section Relations

variable {A : Type*} (c : C) (coord : A → V) (bit : ↥(D.fibre c) → A → Bool)
variable (hbad : ∀ o i, D.inconsistent (coord i) (!(bit o i)) o.val)

include hbad

theorem quotientPositive_commute (u v : A) :
    Commute (D.quotientPositive F (coord u)) (D.quotientPositive F (coord v)) :=
  (D.quotientJoint F c coord bit hbad).commute u v

theorem quotientSign_commute_positive (u v : A) :
    Commute (D.quotientSign F (coord u)) (D.quotientPositive F (coord v)) := by
  have hc := D.quotientPositive_commute F c coord bit hbad u v
  simpa only [quotientSign, two_mul] using (hc.add_left hc).sub_left (Commute.one_left _)

theorem quotientSign_commute (u v : A) :
    Commute (D.quotientSign F (coord u)) (D.quotientSign F (coord v)) := by
  have hc := D.quotientSign_commute_positive F c coord bit hbad u v
  simpa only [quotientSign, two_mul] using (hc.add_right hc).sub_right (Commute.one_right _)

theorem quotientPositive_and_eq (u v w : A) (hand : ∀ o, bit o w = (bit o u && bit o v)) :
    D.quotientPositive F (coord u) * D.quotientPositive F (coord v) =
      D.quotientPositive F (coord w) :=
  (D.quotientJoint F c coord bit hbad).and_eq u v w hand

theorem quotientPositive_inclusion (u v : A) (hinc : ∀ o, bit o v = true → bit o u = true) :
    D.quotientPositive F (coord u) * D.quotientPositive F (coord v) =
      D.quotientPositive F (coord v) :=
  (D.quotientJoint F c coord bit hbad).inclusion u v hinc

theorem quotientPositive_union_eq {T : Type*} [Fintype T] (terms : T → A) (v : A)
    (hcount : ∀ o, (∑ t, if bit o (terms t) then (1 : ℕ) else 0) = if bit o v then 1 else 0) :
    (∑ t, D.quotientPositive F (coord (terms t))) = D.quotientPositive F (coord v) :=
  (D.quotientJoint F c coord bit hbad).union_eq terms v hcount

/-- The binary signs of the selected coordinates multiply to the prescribed parity. -/
theorem quotientSign_product_eq (terms : List A) (b : Bool)
    (hparity : ∀ o, terms.foldr (fun i a => Bool.xor (!(bit o i)) a) false = b) :
    (terms.map (fun i => D.quotientSign F (coord i))).prod = signed b 1 :=
  (D.quotientJoint F c coord bit hbad).sign_product_eq terms b hparity

end Relations

/-- The quotient projections of a fully labelled joint question form a signed context. -/
def quotientSigned (c : C) {k : ℕ} (labels : Bits k ≃ ↥(D.fibre c)) :
    SignedContext (D.QuotientRing F) k where
  outcome s := graphProjection D.test F (.inr (labels s).val)
  sum_outcome := by
    exact (labels.sum_comp (fun o => graphProjection D.test F (.inr o.val))).trans
      (D.fibre_partition F c)
  outcome_star s := graphProjection_star D.test F (.inr (labels s).val)
  outcome_mul s t := by
    by_cases h : s = t
    · subst t
      simp
    · have hctx (o : ↥(D.fibre c)) : D.context o.val = c := by
        simpa [fibre] using o.prop
      have hneq : (labels s).val ≠ (labels t).val :=
        fun he => h (labels.injective (Subtype.ext he))
      simpa [h] using D.joint_orthogonal F (labels s).val (labels t).val
        ((hctx (labels s)).trans (hctx (labels t)).symm) hneq

/-- Compare the spectral and binary signs. A signed label bit of `true`
denotes a negative sign, so it is inconsistent with an affirmative binary bit. -/
theorem quotientSigned_sign (c : C) {k : ℕ} (labels : Bits k ≃ ↥(D.fibre c))
    (coord : Fin k → V)
    (hbad : ∀ s i, D.inconsistent (coord i) (s i) (labels s).val) (i : Fin k) :
    (D.quotientSigned F c labels).sign i = D.quotientSign F (coord i) := by
  apply (D.quotientSigned F c labels).sign_eq_of_binary i _ _ (D.binary F (coord i))
  intro s
  have hz := D.inconsistent_zero F (coord i) (s i) (labels s).val (hbad s i)
  cases hb : s i <;> simpa [hb, quotientSigned] using hz

end
end Networks.Dove.Contexts
