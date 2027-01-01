import Networks.ICSumTable
import Mathlib.MeasureTheory.Measure.Regular

/-!
A finite family of disjoint compact sets can be separated by a finite table of
rational coordinate tests. The conclusion persists under all sufficiently
small changes of the received word.
-/
noncomputable section

namespace Networks.ICSum

open Letters.Channel Letters.Operational Set Filter MeasureTheory
open scoped Topology ENNReal

variable {n : ℕ} {M : Type}

def record (l : List (Fin n × ℚ)) (x : Space n) : List Bool :=
  l.map fun p => decide (x p.1 < (p.2 : ℝ))

theorem measurable_lookup [MeasurableSpace M] (l : List (Fin n × ℚ)) (f : List Bool → M) :
    Measurable (fun x : Space n => f (record l x)) := by
  induction l generalizing f with
  | nil => change Measurable (fun _ : Space n => f []); exact measurable_const
  | cons p l ih =>
    have h : MeasurableSet {x : Space n | x p.1 < (p.2 : ℝ)} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hm : Measurable (fun x : Space n => if x p.1 < (p.2 : ℝ) then
          f (true :: record l x) else f (false :: record l x)) :=
      Measurable.ite h (ih (fun b => f (true :: b))) (ih (fun b => f (false :: b)))
    convert hm using 1
    funext x
    by_cases hx : x p.1 < (p.2 : ℝ) <;> simp [hx, record]

private abbrev PairSpace (n : ℕ) := Space n × Space n

private def splits (p : Fin n × ℚ) : Set (PairSpace n × PairSpace n) :=
  {z | (((z.1.1 + z.2.1) p.1 < (p.2 : ℝ)) ∧ ((p.2 : ℝ) < (z.1.2 + z.2.2) p.1)) ∨
       (((z.1.2 + z.2.2) p.1 < (p.2 : ℝ)) ∧ ((p.2 : ℝ) < (z.1.1 + z.2.1) p.1))}

private theorem splits_open (p : Fin n × ℚ) : IsOpen (splits p) := by
  have ha : Continuous (fun z : PairSpace n × PairSpace n => (z.1.1 + z.2.1) p.1) := by
    fun_prop
  have hb : Continuous (fun z : PairSpace n × PairSpace n => (z.1.2 + z.2.2) p.1) := by
    fun_prop
  have hq : Continuous (fun _ : PairSpace n × PairSpace n => (p.2 : ℝ)) := continuous_const
  exact ((isOpen_lt ha hq).inter (isOpen_lt hq hb)).union
    ((isOpen_lt hb hq).inter (isOpen_lt hq ha))

private theorem exists_split {x y : Space n} (h : x ≠ y) :
    ∃ p : Fin n × ℚ, ((x, y), (0, 0)) ∈ splits p := by
  have ht : ∃ t, x t ≠ y t := by
    by_contra! hxy
    exact h (by ext t; exact hxy t)
  obtain ⟨t, ht⟩ := ht
  rcases lt_or_gt_of_ne ht with hxy | hyx
  · obtain ⟨q,hq⟩ := exists_rat_btwn hxy
    exact ⟨(t,q), Or.inl (by simpa using hq)⟩
  · obtain ⟨q,hq⟩ := exists_rat_btwn hyx
    exact ⟨(t,q), Or.inr (by simpa using hq)⟩

private theorem separating_tests (C : Set (PairSpace n)) (hc : IsCompact C)
    (hsep : ∀ z ∈ C, z.1 ≠ z.2) :
    ∃ (l : List (Fin n × ℚ)) (U : Set (Space n)), U ∈ 𝓝 0 ∧
      ∀ z ∈ C, ∀ a ∈ U, ∀ b ∈ U, record l (z.1 + a) ≠ record l (z.2 + b) := by
  classical
  have h0 : IsCompact ({(0,0)} : Set (PairSpace n)) := isCompact_singleton
  have hcover : C ×ˢ {(0,0)} ⊆ ⋃ p : Fin n × ℚ, splits p := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    change w = (0,0) at hw
    subst w
    exact mem_iUnion.mpr (exists_split (hsep z hz))
  obtain ⟨s,hs⟩ := (hc.prod h0).elim_finite_subcover _ splits_open hcover
  obtain ⟨_,V,_,ho,hC,hV,hsub⟩ := generalized_tube_lemma hc h0
    (isOpen_biUnion (fun p _ => splits_open p)) hs
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp
    (ho.mem_nhds (hV (mem_singleton (0,0))))
  refine ⟨s.toList,U ∩ W,inter_mem hU hW,?_⟩
  intro z hz a ha b hb heq
  have hmem : (z,(a,b)) ∈ ⋃ p ∈ s, splits p := hsub ⟨hC hz, hUW ⟨ha.1,hb.2⟩⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hmem
  obtain ⟨hps,hsplit⟩ := mem_iUnion.mp hp
  have ht : decide ((z.1 + a) p.1 < (p.2 : ℝ)) = decide ((z.2 + b) p.1 < (p.2 : ℝ)) :=
    List.map_inj_left.mp heq p (Finset.mem_toList.mpr hps)
  rcases hsplit with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact h₂.not_gt (of_decide_eq_true (ht.symm.trans (decide_eq_true h₁)))
  · exact h₂.not_gt (of_decide_eq_true (ht.trans (decide_eq_true h₁)))

theorem compact_table [Fintype M] [Nonempty M] (K : M → Set (Space n))
    (hk : ∀ m, IsCompact (K m)) (hsep : ∀ m m', m ≠ m' → Disjoint (K m) (K m')) :
    ∃ (l : List (Fin n × ℚ)) (f : List Bool → M) (U : Set (Space n)), U ∈ 𝓝 0 ∧
      ∀ m, ∀ x ∈ K m, ∀ a ∈ U, f (record l (x + a)) = m := by
  classical
  let I := {p : M × M // p.1 ≠ p.2}
  let C := ⋃ p : I, K p.1.1 ×ˢ K p.1.2
  have hc : IsCompact C := isCompact_iUnion fun p => (hk _).prod (hk _)
  have hs : ∀ z ∈ C, z.1 ≠ z.2 := by
    intro z hz hz'
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (hsep _ _ p.2) hp.1 (hz'.symm ▸ hp.2)
  obtain ⟨l,U,hU,hl⟩ := separating_tests C hc hs
  let P (b : List Bool) (m : M) := ∃ x ∈ K m, ∃ a ∈ U, record l (x + a) = b
  let f (b : List Bool) : M :=
    if h : ∃ m, P b m then h.choose else Classical.arbitrary M
  refine ⟨l,f,U,hU,?_⟩
  intro m x hx a ha
  have h : ∃ m, P (record l (x + a)) m := ⟨m,x,hx,a,ha,rfl⟩
  simp only [f,dite_eq_left h]
  obtain ⟨y,hy,b,hb,hb'⟩ := h.choose_spec
  by_contra hne
  have hmem : (y,x) ∈ C := mem_iUnion.mpr ⟨⟨(h.choose,m),hne⟩,hy,hx⟩
  exact hl _ hmem b hb a ha hb'


/-- For an arbitrary output distribution, the table is robust to a small
perturbation off a single exceptional set of small measure. -/
theorem robust_decoder (u : User n) (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : List (Fin n × ℚ)) (f : List Bool → u.M) (U B : Set (Space n)), U ∈ 𝓝 0 ∧
      MeasurableSet B ∧ μ.real B ≤ δ ∧
      ∀ x ∉ B, ∀ a ∈ U, f (record l (x + a)) = u.decode x := by
  classical
  let A (m : u.M) := u.decode ⁻¹' {m}
  have hm (m : u.M) : MeasurableSet (A m) :=
    u.measurable_decode (measurableSet_singleton m)
  let r := δ / (Fintype.card u.M : ℝ)
  have hc : 0 < (Fintype.card u.M : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 < r := div_pos hδ hc
  choose K hKA hk hμ using fun m => (hm m).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hr).ne'
  have hsep (m m' : u.M) (h : m ≠ m') : Disjoint (K m) (K m') := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    exact h ((show u.decode x = m from hKA m hx).symm.trans (hKA m' hx'))
  obtain ⟨l,f,U,hU,hl⟩ := compact_table K hk hsep
  refine ⟨l,f,U,⋃ m, A m \ K m,hU,
    MeasurableSet.iUnion (fun m => (hm m).diff (hk m).isClosed.measurableSet),?_,?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    have he (m : u.M) : μ.real (A m \ K m) ≤ r := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hμ m).le
      rwa [ENNReal.toReal_ofReal hr.le] at this
    refine (Finset.sum_le_sum (s := Finset.univ) (fun m _ => he m)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_div_cancel₀ _ hc.ne']
  · intro x hx a ha
    apply hl _ x _ a ha
    by_contra hx'
    exact hx (mem_iUnion.mpr ⟨u.decode x, rfl, hx'⟩)

end Networks.ICSum
