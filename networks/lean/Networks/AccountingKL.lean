import Networks.Accounting
import Letters.ListIndex
import Letters.ScoreTest
import Mathlib.Probability.Independence.Basic

/-!
Supermodularity of total correlation for a finite collection of random
variables on standard Borel spaces. The only finiteness hypothesis is on
the divergence of the full joint law from the product of its marginals.
-/

noncomputable section

namespace Networks.Accounting.KL

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Classical

variable {ι E : Type} [Fintype ι] [MeasurableSpace E]
  (μ : Measure (ι → E)) [IsProbabilityMeasure μ]

def product : Measure (ι → E) := Measure.pi fun i => μ.map (Function.eval i)

omit [Fintype ι] in
private theorem prob_eval (i : ι) : IsProbabilityMeasure (μ.map (Function.eval i)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance

instance prob_product : IsProbabilityMeasure (product μ) := by
  let := prob_eval μ
  unfold product
  infer_instance

abbrev pick (X : Set ι) (x : ι → E) : X → E := fun i => x i

omit [Fintype ι] in
theorem measurable_pick (X : Set ι) : Measurable (pick X : (ι → E) → _) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

def tc (X : Set ι) : ℝ≥0∞ :=
  klDiv (μ.map (pick X)) ((product μ).map (pick X))

def rate (n : ℝ) (X : Set ι) : ℝ := (tc μ X).toReal / n

theorem tc_finite (hf : klDiv μ (product μ) ≠ ∞) (X : Set ι) : tc μ X ≠ ∞ :=
  ne_top_of_le_ne_top hf (klDiv_map_le μ (product μ) (measurable_pick X))

theorem tc_empty : tc μ ∅ = 0 := by
  have he : (pick ∅ : (ι → E) → _) = fun _ => (fun i => False.elim i.property) := by
    funext x i
    exact False.elim i.property
  simp [tc, he, Measure.map_const]

theorem rate_empty (n : ℝ) : rate μ n ∅ = 0 := by simp [rate, tc_empty]

theorem tc_singleton (i : ι) : tc μ {i} = 0 := by
  let := prob_eval μ
  let g : E → ({i} : Set ι) → E := fun x _ => x
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_id
  have he : (pick {i} : (ι → E) → _) = g ∘ Function.eval i := by
    funext x j
    simp [pick, g, Set.mem_singleton_iff.mp j.property]
  have hm : (product μ).map (Function.eval i) = μ.map (Function.eval i) :=
    (measurePreserving_eval (fun j => μ.map (Function.eval j)) i).map_eq
  unfold tc
  rw [he, ← Measure.map_map hg (measurable_pi_apply i),
    ← Measure.map_map hg (measurable_pi_apply i), hm, klDiv_self]

theorem rate_singleton (n : ℝ) (i : ι) : rate μ n {i} = 0 := by simp [rate, tc_singleton]

private theorem product_split {X Y : Set ι} (hd : Disjoint X Y) :
    (product μ).map (fun x => (pick X x, pick Y x)) =
      ((product μ).map (pick X)).prod ((product μ).map (pick Y)) := by
  let := prob_eval μ
  have hi : iIndepFun (fun i => (Function.eval i : (ι → E) → E)) (product μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs : IndepFun (pick X) (pick Y) (product μ) :=
    hi.indepFun_set X Y hd (fun i => measurable_pi_apply i)
  exact hs.map_prod_eq_prod_map_map (measurable_pick X).aemeasurable
    (measurable_pick Y).aemeasurable

private theorem tc_union (X Y : Set ι) :
    tc μ (X ∪ Y) = klDiv (μ.map (fun x => (pick X x, pick Y x)))
      ((product μ).map (fun x => (pick X x, pick Y x))) := by
  let f : ((X ∪ Y : Set ι) → E) → (X → E) × (Y → E) :=
    fun x => (fun i => x ⟨i, Or.inl i.property⟩, fun j => x ⟨j, Or.inr j.property⟩)
  let g : (X → E) × (Y → E) → ((X ∪ Y : Set ι) → E) :=
    fun u i => if h : i.val ∈ X then u.1 ⟨i, h⟩ else u.2 ⟨i, i.property.resolve_left h⟩
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    by_cases h : i.val ∈ X <;> simp [g, h] <;> fun_prop
  have hfg : g ∘ (fun x : ι → E => (pick X x, pick Y x)) = pick (X ∪ Y) := by
    funext x i
    simp [g, pick]
  have hm : Measurable (fun x : ι → E => (pick X x, pick Y x)) :=
    (measurable_pick X).prodMk (measurable_pick Y)
  apply le_antisymm
  · have h := klDiv_map_le (μ.map fun x => (pick X x, pick Y x))
      ((product μ).map fun x => (pick X x, pick Y x)) hg
    rw [Measure.map_map hg hm, Measure.map_map hg hm, hfg] at h
    exact h
  · have h := klDiv_map_le (μ.map (pick (X ∪ Y))) ((product μ).map (pick (X ∪ Y))) hf
    rw [Measure.map_map hf (measurable_pick _), Measure.map_map hf (measurable_pick _)] at h
    exact h

variable [StandardBorelSpace E] [Nonempty E]

/-- Chain rule with a fixed, independent auxiliary reference. -/
theorem tc_chain {X Y : Set ι} (hd : Disjoint X Y) :
    tc μ (X ∪ Y) = tc μ X + Letters.ListIndex.info
      (μ.map fun x => (pick X x, pick Y x)) ((product μ).map (pick Y)) := by
  let J := μ.map fun x => (pick X x, pick Y x)
  have hm : Measurable (fun x : ι → E => (pick X x, pick Y x)) :=
    (measurable_pick X).prodMk (measurable_pick Y)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp (S : Set ι) : IsProbabilityMeasure ((product μ).map (pick S)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick S).aemeasurable).mpr inferInstance
  have he : J.fst = μ.map (pick X) := by
    unfold J
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    rfl
  have h := Letters.ListIndex.chain J ((product μ).map (pick X)) ((product μ).map (pick Y))
  rw [he] at h
  rw [tc_union, product_split μ hd]
  exact h

/-- Data processing can only decrease the conditional divergence of the
new coordinates when the conditioning set is reduced. -/
theorem tc_supermod (X Y : Set ι) :
    tc μ X + tc μ Y ≤ tc μ (X ∪ Y) + tc μ (X ∩ Y) := by
  let A := X \ Y
  let B := X ∩ Y
  have hba : Disjoint B A := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hya : Disjoint Y A := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have h1 := tc_chain μ hba
  have h2 := tc_chain μ hya
  rw [show B ∪ A = X by ext i; simp [A, B]] at h1
  rw [show Y ∪ A = X ∪ Y by ext i; simp [A]; tauto] at h2
  let f : (Y → E) → B → E := fun y i => y ⟨i, i.property.2⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm : Measurable (fun x : ι → E => (pick Y x, pick A x)) :=
    (measurable_pick Y).prodMk (measurable_pick A)
  have : IsProbabilityMeasure (μ.map fun x => (pick Y x, pick A x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((product μ).map (pick A)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick A).aemeasurable).mpr inferInstance
  have hd := Letters.ListIndex.forget (μ.map fun x => (pick Y x, pick A x))
    ((product μ).map (pick A)) hf
  rw [Measure.map_map (hf.prodMap measurable_id) hm] at hd
  rw [h1, h2, add_comm _ (tc μ Y), add_comm (tc μ B),
    ← add_assoc]
  exact add_le_add (add_le_add le_rfl hd) le_rfl

theorem rate_supermod {n : ℝ} (hn : 0 < n) (hf : klDiv μ (product μ) ≠ ∞) (X Y : Set ι) :
    rate μ n X + rate μ n Y ≤ rate μ n (X ∪ Y) + rate μ n (X ∩ Y) := by
  unfold rate
  rw [← add_div, ← add_div, ← ENNReal.toReal_add (tc_finite μ hf X) (tc_finite μ hf Y),
    ← ENNReal.toReal_add (tc_finite μ hf _) (tc_finite μ hf _)]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨tc_finite μ hf _, tc_finite μ hf _⟩)
    (tc_supermod μ X Y)) hn.le

private theorem kl_swap {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (ρ σ : Measure (U × V)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] :
    klDiv (ρ.map Prod.swap) (σ.map Prod.swap) = klDiv ρ σ := by
  refine le_antisymm (klDiv_map_le _ _ measurable_swap) ?_
  have h := klDiv_map_le (ρ.map Prod.swap) (σ.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap,
    Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : U × V → U × V) = id from rfl, Measure.map_id, Measure.map_id] at h
  exact h

/-- Decomposition into the two within-group costs and their mutual information.
The identity is valid even when one or more divergences are infinite. -/
theorem tc_decomp {X Y : Set ι} (hd : Disjoint X Y) :
    tc μ (X ∪ Y) = tc μ X + tc μ Y + Letters.ScoreTest.info μ (pick X) (pick Y) := by
  let J := μ.map fun x => (pick X x, pick Y x)
  have hm : Measurable (fun x : ι → E => (pick X x, pick Y x)) :=
    (measurable_pick X).prodMk (measurable_pick Y)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (J.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((product μ).map (pick Y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick Y).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (pick X)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick X).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (pick Y)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pick Y).aemeasurable).mpr inferInstance
  have hx : J.fst = μ.map (pick X) := by
    unfold J
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    rfl
  have hy : J.snd = μ.map (pick Y) := by
    unfold J
    rw [Measure.snd, Measure.map_map measurable_snd hm]
    rfl
  have h := Letters.ListIndex.chain (J.map Prod.swap) ((product μ).map (pick Y)) (μ.map (pick X))
  rw [Letters.ListIndex.info, Measure.fst_map_swap, hy,
    ← Measure.prod_swap (μ := μ.map (pick X)) (ν := (product μ).map (pick Y)), kl_swap,
    ← Measure.prod_swap (μ := μ.map (pick X)) (ν := μ.map (pick Y)), kl_swap] at h
  rw [tc_chain μ hd, add_assoc]
  apply congrArg (tc μ X + ·)
  change Letters.ListIndex.info J _ = _
  rw [Letters.ListIndex.info, hx]
  exact h

/-- The submodular profile attached to a joint law and its per-use
marginal entropy excesses. -/
def profile (q : ι → ℝ) {n : ℝ} (hn : 0 < n) (hf : klDiv μ (product μ) ≠ ∞) : Profile ι :=
  Profile.ofTC q (rate μ n) (rate_empty μ n) (rate_supermod μ hn hf)

theorem info_finite (hf : klDiv μ (product μ) ≠ ∞) {X Y : Set ι} (hd : Disjoint X Y) :
    Letters.ScoreTest.info μ (pick X) (pick Y) ≠ ∞ := by
  have hi := tc_finite μ hf (X ∪ Y)
  rw [tc_decomp μ hd, ENNReal.add_ne_top] at hi
  exact hi.2

theorem profile_H (q : ι → ℝ) {n : ℝ} (hn : 0 < n)
    (hf : klDiv μ (product μ) ≠ ∞) (X : Set ι) :
    (profile μ q hn hf).H X = Profile.marginalSum q X - rate μ n X := rfl

theorem profile_singleton (q : ι → ℝ) {n : ℝ} (hn : 0 < n)
    (hf : klDiv μ (product μ) ≠ ∞) (x : ι) :
    (profile μ q hn hf).H {x} = q x :=
  Profile.ofTC_singleton q _ _ _ (rate_singleton μ n) x

theorem profile_info (q : ι → ℝ) {n : ℝ} (hn : 0 < n)
    (hf : klDiv μ (product μ) ≠ ∞) {X Y : Set ι} (hd : Disjoint X Y) :
    (profile μ q hn hf).info X Y = (Letters.ScoreTest.info μ (pick X) (pick Y)).toReal / n := by
  have he := tc_decomp μ hd
  have hi := tc_finite μ hf (X ∪ Y)
  rw [he, ENNReal.add_ne_top] at hi
  unfold profile
  rw [Profile.ofTC_info _ _ _ _ hd]
  unfold rate
  rw [he, ENNReal.toReal_add hi.1 hi.2,
    ENNReal.toReal_add (tc_finite μ hf X) (tc_finite μ hf Y), add_div, add_div]
  linarith

omit [StandardBorelSpace E] [Nonempty E] in
/-- Selecting a subtuple injectively and computing its own product law
agrees with restricting the original law and product to the same set. -/
theorem tc_reindex {κ : Type} [Fintype κ] (f : κ → ι) (hf : Function.Injective f) :
    klDiv (μ.map (fun x i => x (f i))) (product (μ.map (fun x i => x (f i)))) =
      tc μ (Set.range f) := by
  let R := Set.range f
  let e := Equiv.ofInjective f hf
  let g : (ι → E) → κ → E := fun x i => x (f i)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have := prob_eval μ
  have hi : iIndepFun (fun i => (Function.eval i : (ι → E) → E)) (product μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hp : (product μ).map g = product (μ.map g) := by
    have hh := (hi.precomp hf).map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (f i)).aemeasurable)
    refine hh.trans ?_
    unfold product
    congr 1
    funext i
    rw [Measure.map_map (measurable_pi_apply i) hg,
      (measurePreserving_eval (fun j => μ.map (Function.eval j)) (f i)).map_eq]
    rfl
  change klDiv (μ.map g) (product (μ.map g)) = _
  rw [← hp]
  let u : (R → E) → κ → E := fun x i => x (e i)
  let v : (κ → E) → R → E := fun x j => x (e.symm j)
  have hu : Measurable u := Measurable.of_eval fun _ => measurable_pi_apply _
  have hv : Measurable v := Measurable.of_eval fun _ => measurable_pi_apply _
  have hvg : v ∘ g = pick R := by
    funext x j
    have he : f (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
    simp [v, g, pick, he]
  apply le_antisymm
  · have h := klDiv_map_le (μ.map (pick R)) ((product μ).map (pick R)) hu
    rw [Measure.map_map hu (measurable_pick R), Measure.map_map hu (measurable_pick R)] at h
    exact h
  · have h := klDiv_map_le (μ.map g) ((product μ).map g) hv
    rw [Measure.map_map hv hg, Measure.map_map hv hg, hvg] at h
    exact h

section Rows

variable {m k : ℕ} (ν : Measure (Obs m k → E)) [IsProbabilityMeasure ν]

theorem profile_rowTC (q : Obs m k → ℝ) {n : ℝ} (hn : 0 < n)
    (hf : klDiv ν (product ν) ≠ ∞) (a : Fin m) :
    rowTC (profile ν q hn hf) a = rate ν n (row a) :=
  rowTC_ofTC q _ _ _ (rate_singleton ν n) a

omit [StandardBorelSpace E] [Nonempty E] in
theorem rowTC_eq (a : Fin m) :
    klDiv (ν.map (fun x i => x (.a a i))) (product (ν.map (fun x i => x (.a a i)))) =
      tc ν (row a) := by
  have he : row a = Set.range (Obs.a (k := k) a) := by
    ext x
    simp [row, A, eq_comm]
  rw [he]
  exact tc_reindex ν (Obs.a a) (by intro i j h; simpa using h)

omit [StandardBorelSpace E] [Nonempty E] in
theorem rowTC_le (a : Fin m) :
    klDiv (ν.map (fun x i => x (.a a i))) (product (ν.map (fun x i => x (.a a i)))) ≤
      tc ν (row a) := (rowTC_eq ν a).le

end Rows

end Networks.Accounting.KL
