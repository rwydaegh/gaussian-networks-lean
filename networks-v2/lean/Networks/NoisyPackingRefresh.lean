import Networks.NoisyPackingBook

/-! Simultaneous resampling of the source message and unused relay rows. -/

noncomputable section
namespace Networks.NoisyPacking

open MeasureTheory NoisyCode
open scoped ENNReal Classical

section Products

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : Measure α} {q : Measure β} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

/-- Exchange the two middle entries of two independent pairs. -/
private theorem regroup (p : Measure α) (q : Measure β)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    MeasurePreserving (fun z : (α × β) × (α × β) => ((z.1.1, z.2.1), z.1.2, z.2.2))
      ((p.prod q).prod (p.prod q)) ((p.prod p).prod (q.prod q)) := by
  have swap : MeasurePreserving (fun z : β × α × β => (z.2.1, z.1, z.2.2))
      (q.prod (p.prod q)) (p.prod (q.prod q)) :=
    (measurePreserving_prodAssoc p q q).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id q)).comp
        (measurePreserving_prodAssoc q p q).symm)
  exact (measurePreserving_prodAssoc p p (q.prod q)).symm.comp
    (((MeasurePreserving.id p).prod swap).comp (measurePreserving_prodAssoc p q (p.prod q)))

private theorem merge_prod {f : α × α → α} {g : β × β → β}
    (hf : MeasurePreserving f (p.prod p) p)
    (hg : MeasurePreserving g (q.prod q) q) :
    MeasurePreserving (fun z : (α × β) × (α × β) => (f (z.1.1, z.2.1), g (z.1.2, z.2.2)))
      ((p.prod q).prod (p.prod q)) (p.prod q) :=
  (hf.prod hg).comp (regroup p q)

open Set MeasureTheory.Measure

/-- Pair the two complete tables coordinate by coordinate. Unlike
`arrowProdEquivProdArrow`, the entry type may depend on the relay. -/
private theorem pair_pi {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (p : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (p i)] :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) => fun i => (z.1 i, z.2 i))
      ((Measure.pi p).prod (Measure.pi p)) (Measure.pi fun i => (p i).prod (p i)) := by
  let e : (∀ i, X i × X i) ≃ᵐ ((∀ i, X i) × (∀ i, X i)) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
      measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop }
  refine MeasurePreserving.symm e ⟨e.measurable, ?_⟩
  refine (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi
    isPiSystem_pi isPiSystem_pi
    (FiniteSpanningSetsIn.pi fun i => (p i).toFiniteSpanningSetsIn)
    (FiniteSpanningSetsIn.pi fun i => (p i).toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
  have he : e ⁻¹' (univ.pi s ×ˢ univ.pi t) = univ.pi (fun i => s i ×ˢ t i) := by
    ext z
    simp [e, Set.mem_pi, forall_and]
  rw [e.map_apply, he, pi_pi, pi_pi, pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => prod_prod _ _

private theorem merge_pi {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] (p : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (p i)] (f : ∀ i, X i → X i → X i)
    (hf : ∀ i, MeasurePreserving (fun z : X i × X i => f i z.1 z.2)
      ((p i).prod (p i)) (p i)) :
    MeasurePreserving (fun z : (∀ i, X i) × (∀ i, X i) => fun i => f i (z.1 i) (z.2 i))
      ((Measure.pi p).prod (Measure.pi p)) (Measure.pi p) :=
  (measurePreserving_pi _ p (f := fun i (z : X i × X i) => f i z.1 z.2) hf).comp (pair_pi p)

end Products

open Letters.Channel

variable {ι : Type} {L : ι → ℕ} {n b m : ℕ}

/-- Keep the physical noises, true message and entire visited rows.
Refresh all other source words, relay words, proposals and seeds. -/
def replaceBlock (a : Fin (m + 1)) (k : Row L) (w v : Block L n m) : Block L n m :=
  (w.1, (refresh {a}ᶜ w.2.1.1 v.2.1.1,
     fun i => refresh {k i}ᶜ (w.2.1.2 i) (v.2.1.2 i)),
     fun i => refresh {k i}ᶜ (w.2.2 i) (v.2.2 i))

def replace (a : Fin (m + 1)) (t : NoisyCode.Path L b) (w v : Sample L b n m) : Sample L b n m :=
  fun j => replaceBlock a (previous t j) (w j) (v j)

@[simp] theorem readBlock_replaceBlock (a : Fin (m + 1)) (k : Row L)
    (w v : Block L n m) : readBlock a k (replaceBlock a k w v) = readBlock a k w := by
  simp [readBlock, replaceBlock, refresh]

variable [Fintype ι] (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]

theorem measurePreserving_replaceBlock (a : Fin (m + 1)) (k : Row L) :
    MeasurePreserving (fun z : Block L n m × Block L n m => replaceBlock a k z.1 z.2)
      ((blockLaw L m P Q).prod (blockLaw L m P Q)) (blockLaw L m P Q) := by
  have hx := measurePreserving_refresh (fun _ : Fin (m + 1) => P) {a}ᶜ
  have hr := merge_pi (fun i : ι => Measure.pi fun _ : Label L i => P)
    (fun i => refresh {k i}ᶜ) fun i => measurePreserving_refresh _ _
  have hy := merge_pi (fun i : ι => Measure.pi fun _ : Label L i =>
    Measure.pi fun _ : Label L i => (Q i).prod NoisyCover.uniformSeed)
    (fun i => refresh {k i}ᶜ) fun i => measurePreserving_refresh _ _
  exact merge_prod (p := noiseLaw ι n) (f := Prod.fst) measurePreserving_fst
    (merge_prod (merge_prod hx hr) hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
theorem measurePreserving_replace (a : Fin (m + 1)) (t : NoisyCode.Path L b) :
    MeasurePreserving (fun z : Sample L b n m × Sample L b n m => replace a t z.1 z.2)
      ((sampleLaw L b m P Q).prod (sampleLaw L b m P Q)) (sampleLaw L b m P Q) :=
  merge_pi (fun _ : Fin (b + 1) => blockLaw L m P Q)
    (fun j => replaceBlock a (previous t j))
    fun _ => measurePreserving_replaceBlock P Q a _

theorem candidate_replace (a d : Fin (m + 1)) (hd : d ≠ a) (t u : NoisyCode.Path L b)
    (w v : Sample L b n m) (y : Fin (b + 1) → Space n) (j : Fin (b + 1)) :
    (book (replace a t w v)).candidate y d u j =
      splice (NoisyPath.previousSupport t u j) ((book w).candidate y d u j)
        (readFresh d (previous u j) (u j) (v j)) := by
  have hi (i : ι) : i ∈ NoisyPath.previousSupport t u j ↔ previous u j i ≠ previous t j i := by
    cases j using Fin.cases <;> simp
  simp only [Book.candidate, book, toBook, replace, replaceBlock, splice, readFresh, refresh,
    Set.mem_compl_iff, Set.mem_singleton_iff, hd, not_false_eq_true, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext i
    simp [refresh, hi]
  funext i
  by_cases h : previous u j i = previous t j i <;> simp [refresh, hi, h]

end Networks.NoisyPacking
