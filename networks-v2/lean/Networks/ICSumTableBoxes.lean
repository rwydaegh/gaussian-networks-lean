import Networks.ICSumTableBoxesBase

/-! Conditional on the input messages, a Boolean trace of a receiving
table defines a product of scalar Gaussian intervals. The finite clipping
radius lets us evaluate only bounded intervals. -/

noncomputable section
namespace Networks.ICSum

open Letters.Channel MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {n : ℕ}

private theorem cons_bounds (a : Fin n) (q : ℚ) (b : Bool)
    (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ) (t : ℕ)
    (z : Space n) (i : Fin n) :
    ((lower ((a, q) :: l) (b :: bits) shift t i : ℝ) ≤ z i ∧
      z i < (upper ((a, q) :: l) (b :: bits) shift t i : ℝ)) ↔
    ((lower l bits shift t i : ℝ) ≤ z i ∧ z i < (upper l bits shift t i : ℝ)) ∧
      (a = i → decide ((shift a : ℝ) + z a < (q : ℝ)) = b) := by
  by_cases ha : a = i
  · subst i
    cases b <;> simp [lower, upper, max_le_iff, lt_min_iff] <;> grind
  · simp [lower, upper, ha]

private theorem bounds_iff (l : List (Fin n × ℚ)) (bits : List Bool)
    (shift : Fin n → ℚ) (t : ℕ) (h : l.length = bits.length) (z : Space n) :
    (∀ i, (lower l bits shift t i : ℝ) ≤ z i ∧ z i < (upper l bits shift t i : ℝ)) ↔
    (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧
      (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits := by
  induction l generalizing bits with
  | nil =>
    have h' : bits = [] := List.length_eq_zero_iff.mp h.symm
    subst bits
    simp [lower, upper]
  | cons p l ih =>
    obtain ⟨a, q⟩ := p
    cases bits with
    | nil => simp at h
    | cons b bits =>
      have h' : l.length = bits.length := Nat.succ.inj h
      simp only [cons_bounds, List.map_cons, List.cons.injEq]
      rw [forall_and, ih bits h']
      simp only [forall_eq']
      tauto

/-- A clipped trace is exactly one rectangle in noise coordinates, including
traces with incompatible comparisons, whose rectangle is empty. -/
theorem mass_eq (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ)
    (t : ℕ) (h : l.length = bits.length) :
    (stdGaussian (Space n)).real {z | (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧
      (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits} =
      ∏ i, (gaussianReal 0 1).real
        (Set.Ico (lower l bits shift t i : ℝ) (upper l bits shift t i : ℝ)) := by
  let s := fun i => Set.Ico (lower l bits shift t i : ℝ) (upper l bits shift t i : ℝ)
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hp : MeasurePreserving e (stdGaussian (Space n))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    have hf : MeasurePreserving (@WithLp.toLp 2 (Fin n → ℝ))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) (stdGaussian (Space n)) :=
      ⟨(MeasurableEquiv.toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
    exact hf.symm (MeasurableEquiv.toLp 2 _)
  have he : {z : Space n | (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧
      (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits} =
      e ⁻¹' Set.univ.pi s := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact (bounds_iff l bits shift t h z).symm
  rw [he, measureReal_def, hp.measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

/-- Exhaustion by finite boxes works for all traces, with no restriction
on whether the comparisons pin down every coordinate. -/
theorem mass_tendsto (l : List (Fin n × ℚ)) (bits : List Bool) (shift : Fin n → ℚ) :
    Tendsto (fun t : ℕ => (stdGaussian (Space n)).real
      {z | (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧
        (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits})
      atTop (𝓝 ((stdGaussian (Space n)).real
        {z | (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits})) := by
  let s := {z : Space n |
    (l.map fun p => decide ((shift p.1 : ℝ) + z p.1 < (p.2 : ℝ))) = bits}
  let c := fun t : ℕ => {z : Space n | (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧ z ∈ s}
  have hm : Monotone c := by
    intro t u h z hz
    have ht : (t : ℝ) ≤ u := by exact_mod_cast h
    exact ⟨fun i => ⟨(neg_le_neg ht).trans (hz.1 i).1, (hz.1 i).2.trans_le ht⟩, hz.2⟩
  have he : ⋃ t, c t = s := by
    refine Set.Subset.antisymm (Set.iUnion_subset (fun t z hz => hz.2)) ?_
    intro z hz
    obtain ⟨t, ht⟩ := exists_nat_gt ‖z‖
    refine Set.mem_iUnion.mpr ⟨t, fun i => ?_, hz⟩
    have hi : ‖z i‖ < (t : ℝ) := (PiLp.norm_apply_le z i).trans_lt ht
    rw [Real.norm_eq_abs] at hi
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩
  have h := tendsto_measure_iUnion_atTop (μ := stdGaussian (Space n)) hm
  rw [he] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

end Networks.ICSum
