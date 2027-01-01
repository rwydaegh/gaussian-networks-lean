import Networks.PackingBase
import Networks.GraphInput
import Networks.GraphFillers
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A test on answer occurrences gives a coloured packing test. We retain every
ordered forbidden pair between distinct questions. Pairs in one question have
zero loss for a projective measurement. -/

noncomputable section
namespace Networks.Packing

open Expansion.Projection Capacity.Edge
open scoped Classical

variable {Q V : Type} [Fintype Q] [Fintype V] {n : ℕ} (S : Graph.QuestionTest Q V)

abbrev Outcome (x : Q) := ↥(S.occurrences x)

/-- Use the index of the occurrence itself as its colour. -/
def questions : Test Q (Outcome S) (Fintype.card V) where
  H := Finset.univ.filter fun p => p.1 ≠ p.2
  loopless := by simp
  forbidden x y := Finset.univ.filter fun p => (p.1.val,p.2.val) ∈ S.forbidden
  color _ a := Fintype.equivFin V a.val
  injective _ _ _ h := Subtype.ext ((Fintype.equivFin V).injective h)
  distinct x y _ a b h he := by
    have hab := (Fintype.equivFin V).injective he
    have hbad : (a.val,b.val) ∈ S.forbidden := (Finset.mem_filter.mp h).2
    exact S.loopless b.val (hab ▸ hbad)

def select (v : V) : (x : Q) × Outcome S x :=
  ⟨S.question v, ⟨v, S.mem_occurrences.mpr rfl⟩⟩

@[simp] theorem select_val {x : Q} (a : Outcome S x) :
    select S a.val = ⟨x,a⟩ := by
  rcases a with ⟨v,hv⟩
  have hx := S.mem_occurrences.mp hv
  subst x
  rfl

def flatten (F : ∀ x, Outcome S x → Assignment (Fin n)) (v : V) : Assignment (Fin n) :=
  F (select S v).1 (select S v).2

@[simp] theorem flatten_apply (F : ∀ x, Outcome S x → Assignment (Fin n))
    {x : Q} (a : Outcome S x) : flatten S F a.val = F x a := by
  unfold flatten
  rw [select_val]

@[simp] theorem flatten_restrict (F : V → Assignment (Fin n)) :
    flatten S (fun x (a : Outcome S x) => F a.val) = F := rfl

theorem sum_flatten (F : ∀ x, Outcome S x → Assignment (Fin n)) (x : Q) :
    (∑ i ∈ S.occurrences x, (flatten S F i).val) = ∑ a, (F x a).val := by
  rw [← Finset.sum_attach (S.occurrences x) (fun i => (flatten S F i).val)]
  exact Finset.sum_congr rfl fun a _ => congrArg Subtype.val (flatten_apply S F a)

private theorem orthogonal_of_sum {I : Type} [Fintype I] (P : I → Assignment (Fin n))
    (hs : (∑ i, (P i).val) = 1) (i j : I) (hne : i ≠ j) :
    (P i).val * (P j).val = 0 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    ext k
    exact (he.false k).elim
  | inr hn =>
    have ht : (∑ t, overlap (P i) (P t)) = overlap (P i) (P i) := by
      unfold overlap tau
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, mul_one, (P i).property.2]
    have hz : (∑ t ∈ Finset.univ.erase i, overlap (P i) (P t)) = 0 := by
      exact add_right_cancel ((Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans
        (ht.trans (zero_add _).symm))
    apply GraphFillers.product_zero_of_overlap
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => overlap_nonneg _ _)).mp hz j
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)

/-- Exact completeness alone forces orthogonality of the projection outcomes. -/
theorem pvm_restrict (F : V → Assignment (Fin n))
    (hs : ∀ q, (∑ i ∈ S.occurrences q, (F i).val) = 1) :
    PVM (fun x (a : Outcome S x) => F a.val) := by
  have h (x : Q) : (∑ a : Outcome S x, (F a.val).val) = 1 :=
    (Finset.sum_attach (S.occurrences x) (fun i => (F i).val)).trans (hs x)
  exact ⟨h, fun x => orthogonal_of_sum (fun a : Outcome S x => F a.val) (h x)⟩

private abbrev PairIndex := Σ p : Q × Q, Outcome S p.1 × Outcome S p.2

private def occurrencePair (p : PairIndex S) : V × V := (p.2.1.val,p.2.2.val)

private theorem occurrencePair_injective : Function.Injective (occurrencePair S) := by
  rintro ⟨⟨x,y⟩,a,b⟩ ⟨⟨x',y'⟩,a',b'⟩ h
  have ha : a.val = a'.val := congrArg Prod.fst h
  have hb : b.val = b'.val := congrArg Prod.snd h
  have hx : x = x' := (S.mem_occurrences.mp a.property).symm.trans
    ((congrArg S.question ha).trans (S.mem_occurrences.mp a'.property))
  have hy : y = y' := (S.mem_occurrences.mp b.property).symm.trans
    ((congrArg S.question hb).trans (S.mem_occurrences.mp b'.property))
  subst x' y'
  have ha' := Subtype.ext ha
  have hb' := Subtype.ext hb
  subst a' b'
  rfl

/-- On projective measurements the packing loss equals the original defect,
including all forbidden pairs in their original orientations. -/
theorem defect_flatten (F : ∀ x, Outcome S x → Assignment (Fin n)) (h : PVM F) :
    S.defect (flatten S F) = (questions S).loss F := by
  let I : Finset (PairIndex S) :=
    (questions S).H.sigma fun p => (questions S).forbidden p.1 p.2
  let w (e : V × V) := overlap (flatten S F e.1) (flatten S F e.2)
  have hsub : I.image (occurrencePair S) ⊆ S.forbidden := by
    intro e he
    obtain ⟨⟨⟨x,y⟩,a,b⟩,hi,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).2).2
  have hz : ∀ e ∈ S.forbidden, e ∉ I.image (occurrencePair S) → w e = 0 := by
    rintro ⟨i,j⟩ hij hn
    have he : S.question i = S.question j := by
      by_contra hne
      refine hn (Finset.mem_image.mpr
        ⟨⟨(S.question i,S.question j),(select S i).2,(select S j).2⟩,?_,rfl⟩)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
    let a : Outcome S (S.question i) := ⟨i,S.mem_occurrences.mpr rfl⟩
    let b : Outcome S (S.question i) := ⟨j,S.mem_occurrences.mpr he.symm⟩
    have hab : a ≠ b := by
      intro h'
      have e : i = j := congrArg Subtype.val h'
      exact S.loopless j (e ▸ hij)
    change overlap (flatten S F a.val) (flatten S F b.val) = 0
    rw [flatten_apply, flatten_apply, overlap, h.2 _ _ _ hab]
    simp [tau]
  have hsum : (∑ x, sqNorm ((∑ i ∈ S.occurrences x, (flatten S F i).val) - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [sum_flatten, h.1 x]
    simp [sqNorm,tau]
  rw [Graph.QuestionTest.defect, hsum, zero_add]
  change (∑ e ∈ S.forbidden, w e) = _
  rw [← Finset.sum_subset hsub hz, Finset.sum_image (occurrencePair_injective S).injOn]
  unfold I Test.loss
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  simp only [w, occurrencePair, flatten_apply]

end Networks.Packing
