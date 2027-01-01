import Networks.GamePorts

/-! Compare the loss of the test list with the loss of its distinct forbidden pairs. -/

namespace Networks.GameLoss

open Capacity Matrix BigOperators GamePorts
open scoped Classical Matrix Matrix.Norms.Frobenius

noncomputable section

variable {d k : ℕ} {κ : ℝ} (P : PortData 16 d κ)
local notation "Mat" k => Matrix (Fin k) (Fin k) ℝ
local notation "Ans" => Fin 16 × Fin 16

/-- The loss on distinct directed point comparisons with each forbidden answer pair charged once. -/
def simple (Q : Point P → Fin 16 → Mat k) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e : Point P × Point P => RawAdj P e.1 e.2),
    ∑ ab ∈ Finset.univ.filter (fun ab : Ans => RawBad P e.1 e.2 ab.1 ab.2),
      (Q e.1 ab.1 * Q e.2 ab.2).trace) / k

private abbrev Key := (Point P × Point P) × Ans
private abbrev MoveAnswers := {ab : Ans // ab.1 ≠ ab.2}
private abbrev Occ := (Σ t : P.T, ↥(P.game.losing t)) ⊕ (Fin d × Point P × MoveAnswers)

private def key : Occ P → Key P
  | .inl ⟨t, ab⟩ => ((P.game.port (t, false), P.game.port (t, true)), ab.val)
  | .inr ⟨g, p, ab⟩ => ((p, move P g p), ab.val)

private def keyTrace (Q : Point P → Fin 16 → Mat k) (z : Key P) : ℝ :=
  (Q z.1.1 z.2.1 * Q z.1.2 z.2.2).trace

private theorem trace_nonneg (A B : Mat k) (hA : Edge.IsProjection A) (hB : Edge.IsProjection B) :
    0 ≤ (A * B).trace := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (A * B)).trace_nonneg
  rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, hA.1, hB.1] at h
  have he : B * A * (A * B) = B * (A * A) * B := by simp only [mul_assoc]
  rwa [he, hA.2, trace_mul_cycle, hB.2, trace_mul_comm B A] at h

private theorem keyTrace_nonneg {Q : Point P → Fin 16 → Mat k}
    (hp : ∀ p a, Edge.IsProjection (Q p a)) (z : Key P) : 0 ≤ keyTrace P Q z :=
  trace_nonneg _ _ (hp _ _) (hp _ _)

private def keys : Finset (Key P) := Finset.univ.filter fun z =>
  RawAdj P z.1.1 z.1.2 ∧ RawBad P z.1.1 z.1.2 z.2.1 z.2.2

private def occurrences : Finset (Occ P) := Finset.univ.filter fun i =>
  (key P i).1.1 ≠ (key P i).1.2

private theorem simple_eq (Q : Point P → Fin 16 → Mat k) :
    simple P Q = (∑ z ∈ keys P, keyTrace P Q z) / k := by
  unfold simple keys
  apply congrArg (fun r : ℝ => r / k)
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases he : RawAdj P p q <;> simp [he, keyTrace]

private theorem sum_moveAnswers (Q : Point P → Fin 16 → Mat k) (p q : Point P) :
    (∑ ab : MoveAnswers, (Q p ab.val.1 * Q q ab.val.2).trace) = mismatch Q p q := by
  calc
    _ = ∑ ab : Ans, if ab.1 ≠ ab.2 then (Q p ab.1 * Q q ab.2).trace else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mismatch, ← Finset.sum_filter, Finset.filter_ne]

private theorem total_eq (Q : Point P → Fin 16 → Mat k) :
    total P Q = (∑ i : Occ P, keyTrace P Q (key P i)) / k := by
  unfold total
  apply congrArg (fun r : ℝ => r / k)
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Capacity.Ports.testTotal, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun t _ => (Finset.sum_coe_sort (P.game.losing t) _).symm
  · simp only [Fintype.sum_prod_type, key, keyTrace, sum_moveAnswers]

private theorem key_mem {i : Occ P} (hi : i ∈ occurrences P) : key P i ∈ keys P := by
  have hne := (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases i with ⟨t, ab⟩ | ⟨g, p, ab⟩
  · exact ⟨⟨hne, Or.inl ⟨t, rfl, rfl⟩⟩, Or.inl ⟨t, rfl, rfl, ab.property⟩⟩
  · exact ⟨⟨hne, Or.inr ⟨g, rfl⟩⟩, Or.inr ⟨⟨g, rfl⟩, ab.property⟩⟩

private theorem exists_occurrence {z : Key P} (hz : z ∈ keys P) :
    ∃ i ∈ occurrences P, key P i = z := by
  rcases z with ⟨⟨p, q⟩, a, b⟩
  rcases (Finset.mem_filter.mp hz).2 with ⟨⟨hne, _⟩, hbad⟩
  rcases hbad with ⟨t, rfl, rfl, hab⟩ | ⟨⟨g, hm⟩, hab⟩
  · exact ⟨.inl ⟨t, ⟨(a, b), hab⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  · change move P g p = q at hm
    subst q
    exact ⟨.inr ⟨g, p, ⟨(a, b), hab⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩

private def fibre (z : Key P) : Finset (Occ P) :=
  (occurrences P).filter fun i => key P i = z

private theorem fibre_card_lower {z : Key P} (hz : z ∈ keys P) : 1 ≤ (fibre P z).card := by
  obtain ⟨i, hi, he⟩ := exists_occurrence P hz
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩

private def label : Occ P → Unit ⊕ Fin d
  | .inl _ => .inl ()
  | .inr ⟨g, _, _⟩ => .inr g

private theorem fibre_card_upper (z : Key P) : (fibre P z).card ≤ d + 1 := by
  have h := Finset.card_le_card_of_injOn (s := fibre P z) (t := Finset.univ) (label P)
    (fun _ _ => Finset.mem_univ _)
  suffices hinj : ((fibre P z : Finset (Occ P)) : Set (Occ P)).InjOn (label P) by
    simpa [Fintype.card_sum, Nat.add_comm] using h hinj
  intro i hi j hj hl
  have he : key P i = key P j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  rcases i with ⟨t, ab⟩ | ⟨g, p, ab⟩ <;> rcases j with ⟨u, cd⟩ | ⟨g', p', cd⟩
  · have ht : t = u := congrArg Prod.fst
      (P.game.port_injective (congrArg (fun x : Key P => x.1.1) he))
    subst u
    apply congrArg Sum.inl
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.snd he)))
  · cases hl
  · cases hl
  · have hg : g = g' := Sum.inr.inj hl
    have hp : p = p' := congrArg (fun x : Key P => x.1.1) he
    have hab : ab = cd := Subtype.ext (congrArg Prod.snd he)
    subst g'
    subst p'
    subst cd
    rfl

private theorem sum_occurrences (Q : Point P → Fin 16 → Mat k) :
    (∑ i ∈ occurrences P, keyTrace P Q (key P i)) =
      ∑ z ∈ keys P, ((fibre P z).card : ℝ) * keyTrace P Q z := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := keys P) (fun _ hi => key_mem P hi)]
  simp only [fibre, Finset.sum_const, nsmul_eq_mul]

/-- The loss on the graph of distinct forbidden pairs is nonnegative. -/
theorem simple_nonneg (Q : Point P → Fin 16 → Mat k) (hp : ∀ p a, Edge.IsProjection (Q p a)) :
    0 ≤ simple P Q := by
  rw [simple_eq]
  exact div_nonneg (Finset.sum_nonneg fun z _ => keyTrace_nonneg P hp z) (Nat.cast_nonneg _)

/-- The test list counts each forbidden pair at least once. -/
theorem simple_le_total (Q : Point P → Fin 16 → Mat k) (hp : ∀ p a, Edge.IsProjection (Q p a)) :
    simple P Q ≤ total P Q := by
  rw [simple_eq, total_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ keys P, ((fibre P z).card : ℝ) * keyTrace P Q z :=
      Finset.sum_le_sum fun z hz => le_mul_of_one_le_left (keyTrace_nonneg P hp z)
        (by exact_mod_cast fibre_card_lower P hz)
    _ = _ := (sum_occurrences P Q).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      keyTrace_nonneg P hp (key P i)

private theorem loop_trace_zero {Q : Point P → Fin 16 → Mat k}
    (hp : ∀ p a, Edge.IsProjection (Q p a)) (hc : ∀ p, (∑ a, Q p a) = 1)
    (i : Occ P) (hi : i ∉ occurrences P) : keyTrace P Q (key P i) = 0 := by
  have he : (key P i).1.1 = (key P i).1.2 := by simpa [occurrences] using hi
  rcases i with ⟨t, ab⟩ | ⟨g, p, ab⟩
  · cases congrArg Prod.snd (P.game.port_injective he)
  · have hm := sum_sq_norm_eq_two_mul_mismatch Q p p (hp p) (hp p) (hc p) (hc p)
    have hz : (∑ a, ‖Q p a - Q p a‖ ^ 2) = 0 := by simp
    rw [hz] at hm
    have hm0 : mismatch Q p p = 0 := by linarith only [hm]
    have he' : p = move P g p := he
    have hab : ab.val.2 ∈ (Finset.univ : Finset (Fin 16)).erase ab.val.1 :=
      Finset.mem_erase.mpr ⟨Ne.symm ab.property, Finset.mem_univ _⟩
    have hsingle : (Q p ab.val.1 * Q p ab.val.2).trace ≤ mismatch Q p p := by
      refine (Finset.single_le_sum (f := fun b => (Q p ab.val.1 * Q p b).trace)
        (fun b _ => trace_nonneg _ _ (hp _ _) (hp _ _)) hab).trans ?_
      unfold mismatch
      exact Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg fun b _ => trace_nonneg _ _ (hp p a) (hp p b))
        (Finset.mem_univ ab.val.1)
    change (Q p ab.val.1 * Q (move P g p) ab.val.2).trace = 0
    rw [← he']
    exact le_antisymm (hm0 ▸ hsingle) (trace_nonneg _ _ (hp _ _) (hp _ _))

/-- There is at most one matched test and at most `d` consistency tests per forbidden pair.
    Self comparisons have zero loss for complete projective measurements. -/
theorem total_le_simple (Q : Point P → Fin 16 → Mat k) (hp : ∀ p a, Edge.IsProjection (Q p a))
    (hcomplete : ∀ p, (∑ a, Q p a) = 1) : total P Q ≤ ((d : ℝ) + 1) * simple P Q := by
  rw [total_eq, simple_eq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ i ∈ occurrences P, keyTrace P Q (key P i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      exact fun i _ hi => loop_trace_zero P hp hcomplete i hi
    _ = _ := sum_occurrences P Q
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      have hc : ((fibre P z).card : ℝ) ≤ (d : ℝ) + 1 := by
        exact_mod_cast fibre_card_upper P z
      exact mul_le_mul_of_nonneg_right hc (keyTrace_nonneg P hp z)

end
end Networks.GameLoss
