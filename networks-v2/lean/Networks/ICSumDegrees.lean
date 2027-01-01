import Networks.ICSum
import Networks.CutDegree
import Networks.NoUniformNames

/-! The fixed user count in the classification also suffices for all
computably enumerable degrees and the halting example. -/

namespace Networks.ICSum

open Capacity Degree
open scoped Computability

/-- Here the left side means exactly a program printing a nondecreasing
sequence of nonnegative rationals with finite limit A. -/
theorem fixed_users_limits (heat : Heat.Comparison) (body : Price.PackedBody Range.programBody9) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, u = 1 ∨ u = Real.log 2 → ∀ A : ℝ,
      (∃ c, NoUniform.Prints c A) ↔ ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧
        H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A := by
  obtain ⟨n,hn,h⟩ := fixed_users heat body
  exact ⟨n,hn,fun u hu A => (NoUniform.prints_iff A).trans (h u hu A)⟩

/-- The example uses independent messages and separate decoders. -/
theorem halting_example (heat : Heat.Comparison) (body : Price.PackedBody Range.programBody9) :
    ∃ n : ℕ, 0 < n ∧ ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧
      H.sumCapacity = H.averageSumCapacity ∧
      H.sumCapacity = digitSum quarterWeights Halts ∧
      ¬ IsComputableReal H.sumCapacity ∧ HasRealDegree H.sumCapacity (setOracle Halts) := by
  obtain ⟨n,hn,h⟩ := fixed_users heat body
  obtain ⟨hl,hc,hd⟩ := quarterSum_degree
  obtain ⟨H,hp,hs,ha⟩ := (h 1 (Or.inl rfl) _).mp
    ⟨tsum_nonneg (digit_nonneg quarterWeights_pos Halts),hl⟩
  rw [div_one] at hs ha
  exact ⟨n,hn,H,hp,hs.trans ha.symm,hs,hs.symm ▸ hc,hs.symm ▸ hd⟩

/-- The degree spectrum for one fixed number of users. -/
theorem fixed_users_degrees (heat : Heat.Comparison) (body : Price.PackedBody Range.programBody9) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, u = 1 ∨ u = Real.log 2 → ∀ g : ℕ →. ℕ,
      (∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g) ↔
      ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧ H.sumCapacity = H.averageSumCapacity ∧
        HasRealDegree (H.sumCapacity / u) g := by
  obtain ⟨n,hn,h⟩ := fixed_users heat body
  refine ⟨n,hn,fun u hu g => ?_⟩
  constructor
  · rintro ⟨P,hP,h₁,h₂⟩
    obtain ⟨hl,hd⟩ := quarterSum_ce_degree hP
    obtain ⟨H,hp,hs,_⟩ := (h u hu (digitSum quarterWeights P)).mp ⟨tsum_nonneg (digit_nonneg quarterWeights_pos P),hl⟩
    refine ⟨H,hp,(enumeration H hp u hu).1,?_⟩
    rw [hs]
    refine hasRealDegree_iff.mpr fun O => ?_
    rw [hasRealDegree_iff.mp hd O]
    exact ⟨fun h => h₂.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf]),
      fun h => h₁.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf])⟩
  · rintro ⟨H,hp,_,hd⟩
    exact (leftCE_degree_iff g).mp ⟨_,(enumeration H hp u hu).2.2,hd⟩

end Networks.ICSum

#print axioms Networks.ICSum.fixed_users_limits
#print axioms Networks.ICSum.halting_example
#print axioms Networks.ICSum.fixed_users_degrees
