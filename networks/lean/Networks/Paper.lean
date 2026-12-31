import Networks.RangeTransfer
import Networks.CutDegree

/-!
The realization direction, the lower-enumeration direction and the
halting-degree corollary are separated. Neither direction is postulated as
an axiom. The numerical example uses bits per channel use.
-/

noncomputable section
namespace Networks.Paper

open Networks.Range
open scoped Computability

variable {k : ℕ} {H₀ : ScalarIC (Fin k)}

/-- In particular, the *same* capacity has all three error and power
interpretations. Only the gains on a fixed support may depend on the set. -/
theorem ce_instance (hk : 0 < k) (hc : CoreFamily H₀) (hp : RelayInputs k)
    {P : ℕ → Prop} (hP : REPred P) :
    ∃ H : RelayChannel (ExactNode k),
      ((exactWiring H₀).atRate (digitSum quarterWeights P)).Fits H ∧
      H.capacity / Real.log 2 = digitSum quarterWeights P ∧
      H.averageCapacity / Real.log 2 = digitSum quarterWeights P ∧
      H.maximalCapacity / Real.log 2 = digitSum quarterWeights P ∧
      HasRealDegree (H.capacity / Real.log 2) (setOracle P) := by
  obtain ⟨hl,hd⟩ := quarterSum_ce_degree hP
  have hn : 0 ≤ digitSum quarterWeights P := tsum_nonneg (digit_nonneg quarterWeights_pos P)
  obtain ⟨H,hs,h1,h2,h3⟩ := exact_range_bits hk hc hp _ hn hl
  exact ⟨H,hs,h1,h2,h3,h1.symm ▸ hd⟩

/-- A fixed network, chosen before any approximation request. Its gain
support is the positive-target support even though we cannot compute the sum. -/
theorem halting_instance (hk : 0 < k) (hc : CoreFamily H₀) (hp : RelayInputs k) :
    ∃ H : RelayChannel (ExactNode k), (exactWiring H₀).Fits H ∧
      H.capacity / Real.log 2 = digitSum quarterWeights Halts ∧
      ¬ IsComputableReal (H.capacity / Real.log 2) ∧
      HasRealDegree (H.capacity / Real.log 2) (setOracle Halts) := by
  obtain ⟨H,hs,h1,_,_,hd⟩ := ce_instance hk hc hp halts_re
  have hn := quarterSum_degree.2.1
  have hz : digitSum quarterWeights Halts ≠ 0 := by
    intro he
    exact hn (he.symm ▸ IsComputableReal.zero)
  have hpos := lt_of_le_of_ne
    (show 0 ≤ digitSum quarterWeights Halts from tsum_nonneg (digit_nonneg quarterWeights_pos Halts))
    hz.symm
  refine ⟨H,?_,h1,?_,hd⟩
  · simpa [Wiring.atRate, Wiring.Fits, hpos] using hs
  · rwa [h1]

/-- Lower enumeration of capacities in bits remains a separate input.
For degree exclusion it suffices to have it for each fixed network. -/
def EnumerableValues : Prop :=
  ∀ (ι : Type) [Fintype ι] (H : RelayChannel ι), LeftCE (H.capacity / Real.log 2)

theorem degree_classification (hk : 0 < k) (hc : CoreFamily H₀)
    (hp : RelayInputs k) (he : EnumerableValues) (g : ℕ →. ℕ) :
    (∃ (ι : Type) (_inst : Fintype ι) (H : RelayChannel ι),
      HasRealDegree (H.capacity / Real.log 2) g) ↔
      ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g := by
  constructor
  · rintro ⟨ι,hi,H,hd⟩
    exact (leftCE_degree_iff g).mp ⟨_, he ι H, hd⟩
  · rintro ⟨P,hP,h₁,h₂⟩
    obtain ⟨H,_,_,_,_,hd⟩ := ce_instance hk hc hp hP
    refine ⟨ExactNode k, inferInstance, H, hasRealDegree_iff.mpr fun O => ?_⟩
    rw [hasRealDegree_iff.mp hd O]
    exact ⟨fun h => h₂.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf]),
      fun h => h₁.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf])⟩

/-- The converse input is an enumeration at each fixed network, with an
explicit least-upper-bound property for the operational rates. An algorithm
uniform in network data, as in the draft, would suffice. -/
def OperationalEnumeration : Prop :=
  ∀ (ι : Type) [Fintype ι] (H : RelayChannel ι),
    ∃ B : ℝ, IsLUB {R | H.achievable R} B ∧ LeftCE (B / Real.log 2)

theorem enumeration_bounds (he : OperationalEnumeration)
    {ι : Type} [Fintype ι] (H : RelayChannel ι) :
    0 ≤ H.capacity / Real.log 2 ∧ LeftCE (H.capacity / Real.log 2) := by
  obtain ⟨B,hB,h⟩ := he ι H
  have heq : H.capacity = B :=
    hB.csSup_eq ⟨0,H.zero_achievable⟩
  rw [heq]
  exact ⟨div_nonneg (hB.1 H.zero_achievable) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le, h⟩

theorem capacity_range_iff (hk : 0 < k) (hc : CoreFamily H₀)
    (hp : RelayInputs k) (he : OperationalEnumeration) (x : ℝ) :
    (∃ (ι : Type) (_inst : Fintype ι) (H : RelayChannel ι),
      H.capacity / Real.log 2 = x) ↔ 0 ≤ x ∧ LeftCE x := by
  constructor
  · rintro ⟨ι,hi,H,rfl⟩
    exact enumeration_bounds he H
  · rintro ⟨hn,hl⟩
    obtain ⟨H,_,hx,_⟩ := exact_range_bits hk hc hp x hn hl
    exact ⟨ExactNode k, inferInstance, H, hx⟩

/-- The order of quantifiers is common to the numerical range and degree
conclusions. The same positive support works for all positive targets. -/
theorem range_and_degrees (hk : 0 < k) (hf : NominalFamily H₀)
    (hp : RelayInputs k) (he : OperationalEnumeration) :
    (∃ w : Wiring (ExactNode k), ∀ u : ℝ, u = 1 ∨ u = Real.log 2 →
      ∀ A : ℝ, 0 ≤ A → LeftCE A →
        ∃ H : RelayChannel (ExactNode k), (w.atRate A).Fits H ∧
          H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A) ∧
    (∀ x : ℝ, (∃ (ι : Type) (_inst : Fintype ι) (H : RelayChannel ι),
      H.capacity / Real.log 2 = x) ↔ 0 ≤ x ∧ LeftCE x) ∧
    (∀ g : ℕ →. ℕ, (∃ (ι : Type) (_inst : Fintype ι) (H : RelayChannel ι),
      HasRealDegree (H.capacity / Real.log 2) g) ↔
      ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g) :=
  ⟨nominal_range hk hf hp, capacity_range_iff hk hf.toCoreFamily hp he,
    degree_classification hk hf.toCoreFamily hp (fun _ _ H => (enumeration_bounds he H).2)⟩

end Networks.Paper

#print axioms Networks.Paper.range_and_degrees

#print axioms Networks.Paper.capacity_range_iff

#print axioms Networks.Paper.halting_instance
#print axioms Networks.Paper.degree_classification

