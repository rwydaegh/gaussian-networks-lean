import Networks.ICSumTableBoxes

/-! Marginal decoding success as a finite sum of masses of Boolean traces. -/

noncomputable section
namespace Networks.ICSum

open Letters.Channel MeasureTheory ProbabilityTheory

variable {n : ℕ}

theorem measurable_trace (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ) :
    MeasurableSet {z : Space n |
      (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits} := by
  induction l generalizing bits with
  | nil => cases bits <;> simp
  | cons p l ih =>
    cases bits with
    | nil => simp
    | cons b bits =>
      simp only [List.map_cons, List.cons.injEq, Set.ofPred_and]
      refine MeasurableSet.inter ?_ (ih bits)
      have hm : MeasurableSet {z : Space n | (shift p.1 : ℝ) + z p.1 < (p.2 : ℝ)} :=
        measurableSet_lt (by fun_prop) measurable_const
      cases b
      · simp only [decide_eq_false_iff_not]
        exact hm.compl
      · simpa only [decide_eq_true_eq] using hm

/-- Sum over all comparison results accepted as message `m`. Repeated
thresholds and unused answer strings do not affect the identity. -/
theorem mass_partition_finset {M : Type} [DecidableEq M] (l : List (Fin n × ℚ))
    (shift : Fin n → ℚ) (d : List Bool → M) (m : M) (s : Finset (List Bool))
    (hs : ∀ bits : List Bool, bits.length = l.length → bits ∈ s) :
    (stdGaussian (Space n)).real
      {z | d (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = m} =
      ∑ bits ∈ s, if d bits = m then (stdGaussian (Space n)).real
        {z | (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits}
        else 0 := by
  let f := fun z : Space n => l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))
  have he : {z | d (f z) = m} = f ⁻¹' (↑(s.filter fun bits => d bits = m) : Set (List Bool)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter]
    exact (and_iff_right (hs (f z) (List.length_map _))).symm
  change (stdGaussian (Space n)).real {z | d (f z) = m} = _
  rw [he, ← Finset.sum_filter]
  symm
  exact sum_measureReal_preimage_singleton _ (f := f)
    (fun bits _ => measurable_trace l bits shift)

/-- Index the partition by all fixed-length answer strings. -/
theorem mass_partition {M : Type} [DecidableEq M] (l : List (Fin n × ℚ))
    (shift : Fin n → ℚ) (d : List Bool → M) (m : M) :
    (stdGaussian (Space n)).real
      {z | d (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = m} =
      ∑ bits : Fin l.length → Bool, if d (List.ofFn bits) = m then (stdGaussian (Space n)).real
        {z | (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = List.ofFn bits}
        else 0 := by
  let s := (Finset.univ : Finset (Fin l.length → Bool)).image List.ofFn
  have hs : ∀ bits : List Bool, bits.length = l.length → bits ∈ s := by
    intro bits he
    unfold s
    rw [← he]
    exact Finset.mem_image.mpr ⟨bits.get, Finset.mem_univ _, List.ofFn_get _⟩
  rw [mass_partition_finset l shift d m s hs]
  exact Finset.sum_image List.ofFn_injective.injOn

end Networks.ICSum
