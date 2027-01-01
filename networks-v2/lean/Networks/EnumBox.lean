import Networks.RelayModel

/-!
A finite family of disjoint rational boxes covering a compact sample set.
A separate grid is used for each message. Only cells meeting the set are kept.
-/

noncomputable section

namespace Networks.Enum

variable {S M J : Type} [TopologicalSpace S] [Finite M] [Finite J]

private theorem finite_grid_image (msg : S → M) (z : S → J → ℝ)
    (hz : ∀ j, Continuous fun w => z w j) {K : Set S} (hK : IsCompact K) (q : ℝ) :
    ((fun x => (msg x, fun j => ⌊z x j / q⌋)) '' K).Finite := by
  let t (j : J) : Set ℤ := (fun x => ⌊z x j / q⌋) '' K
  have ht (j : J) : (t j).Finite := by
    have hc : ContinuousOn (fun x => z x j / q) K := ((hz j).div_const q).continuousOn
    obtain ⟨a, ha⟩ := hK.bddBelow_image hc
    obtain ⟨b, hb⟩ := hK.bddAbove_image hc
    refine (Set.finite_Icc ⌊a⌋ ⌊b⌋).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Int.floor_mono (ha ⟨x, hx, rfl⟩), Int.floor_mono (hb ⟨x, hx, rfl⟩)⟩
  refine ((Set.finite_univ (α := M)).prod (Set.Finite.pi' ht)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Set.mem_univ _, fun _ => ⟨x, hx, rfl⟩⟩

private theorem floor_mem_cell (x : ℝ) {q : ℚ} (hq : 0 < (q : ℝ)) :
    x ∈ Set.Ico (((⌊x / (q : ℝ)⌋ : ℚ) * q : ℚ) : ℝ)
      ((((⌊x / (q : ℝ)⌋ : ℚ) + 1) * q : ℚ) : ℝ) := by
  push_cast
  exact ⟨(le_div_iff₀ hq).mp (Int.floor_le _),
    (div_lt_iff₀ hq).mp (Int.lt_floor_add_one _)⟩

/-- Each box carries a representative in the compact set. Distinct indices with
the same message have disjoint half-open intervals in at least one coordinate. -/
theorem grid_cover (msg : S → M) (z : S → J → ℝ)
    (hz : ∀ j, Continuous fun w => z w j) {K : Set S} (hK : IsCompact K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (I : Type) (_ : Fintype I) (w : I → S) (lo hi : I → J → ℚ),
      (∀ i, w i ∈ K) ∧
      (∀ i j, z (w i) j ∈ Set.Ico (lo i j : ℝ) (hi i j : ℝ)) ∧
      (∀ i j, (hi i j : ℝ) - lo i j < δ) ∧
      (∀ x ∈ K, ∃ i, msg x = msg (w i) ∧ ∀ j, z x j ∈ Set.Ico (lo i j : ℝ) (hi i j : ℝ)) ∧
      (∀ i i', i ≠ i' → msg (w i) = msg (w i') → ∃ j, hi i j ≤ lo i' j ∨ hi i' j ≤ lo i j) := by
  classical
  obtain ⟨q, hq, hqd⟩ := exists_rat_btwn hd
  let code (x : S) := (msg x, fun j => ⌊z x j / (q : ℝ)⌋)
  let I := ↥(code '' K)
  have he (i : I) : ∃ x ∈ K, code x = i.val := i.property
  choose w hw hw' using he
  let lo (i : I) (j : J) : ℚ := (i.val.2 j : ℚ) * q
  let hi (i : I) (j : J) : ℚ := ((i.val.2 j : ℚ) + 1) * q
  have hin (x : S) (i : I) (hc : code x = i.val) (j : J) :
      z x j ∈ Set.Ico (lo i j : ℝ) (hi i j : ℝ) := by
    simp only [lo, hi, ← hc]
    exact floor_mem_cell _ hq
  refine ⟨I, (finite_grid_image msg z hz hK q).fintype, w, lo, hi, hw,
    fun i => hin (w i) i (hw' i), ?_, ?_, ?_⟩
  · intro i j
    simp only [lo, hi]
    push_cast
    linarith
  · intro x hx
    let i : I := ⟨code x, x, hx, rfl⟩
    exact ⟨i, congrArg Prod.fst (hw' i).symm, hin x i rfl⟩
  · intro i i' hne hm
    have hdif : i.val.2 ≠ i'.val.2 := by
      intro h
      apply hne
      refine Subtype.ext (Prod.ext ?_ h)
      rw [← hw' i, ← hw' i']
      exact hm
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hdif
    have hq' : 0 ≤ q := by exact_mod_cast hq.le
    refine ⟨j, ?_⟩
    rcases lt_or_gt_of_ne hj with h | h
    · left
      apply mul_le_mul_of_nonneg_right _ hq'
      exact_mod_cast (show i.val.2 j + 1 ≤ i'.val.2 j by omega)
    · right
      apply mul_le_mul_of_nonneg_right _ hq'
      exact_mod_cast (show i'.val.2 j + 1 ≤ i.val.2 j by omega)

/-- Finite numbering for a certificate with an explicit length. -/
theorem grid_cover_fin (msg : S → M) (z : S → J → ℝ)
    (hz : ∀ j, Continuous fun w => z w j) {K : Set S} (hK : IsCompact K)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (N : ℕ) (w : Fin N → S) (lo hi : Fin N → J → ℚ),
      (∀ i, w i ∈ K) ∧
      (∀ i j, z (w i) j ∈ Set.Ico (lo i j : ℝ) (hi i j : ℝ)) ∧
      (∀ i j, (hi i j : ℝ) - lo i j < δ) ∧
      (∀ x ∈ K, ∃ i, msg x = msg (w i) ∧ ∀ j, z x j ∈ Set.Ico (lo i j : ℝ) (hi i j : ℝ)) ∧
      (∀ i i', i ≠ i' → msg (w i) = msg (w i') → ∃ j, hi i j ≤ lo i' j ∨ hi i' j ≤ lo i j) := by
  obtain ⟨I, inst, w, lo, hi, hw, hmem, hwidth, hcover, hsep⟩ :=
    grid_cover msg z hz hK hd
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, w ∘ e, lo ∘ e, hi ∘ e, fun i => hw (e i),
    fun i => hmem (e i), fun i => hwidth (e i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hm, hz'⟩ := hcover x hx
    obtain ⟨k, rfl⟩ := e.surjective i
    exact ⟨k, hm, hz'⟩
  · intro i i' hne hm
    exact hsep (e i) (e i') (e.injective.ne hne) hm

end Networks.Enum
