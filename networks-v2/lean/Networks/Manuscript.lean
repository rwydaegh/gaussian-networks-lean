import Networks.RangePhysical
import Networks.ExactReceiver
import Networks.EnumOperational
import Networks.NoUniformNames
import Networks.NoUniformNetwork

noncomputable section
namespace Networks.Manuscript

open Networks.Range
open scoped Computability

def UnitScale (u : ℝ) : Prop := u = 1 ∨ u = Real.log 2

/-- Choose the graph before the target value and the rate unit. -/
def FixedTopology : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k), ∀ u : ℝ, UnitScale u →
    ∀ x : ℝ, 0 ≤ x → LeftCE x →
      ∃ H : FullRelayChannel (ExactNode k), H.direct = 0 ∧
        (w.atRate x).Fits H.toRelayChannel ∧
        H.capacity / u = x ∧ H.averageCapacity / u = x ∧
        H.toRelayChannel.maximalCapacity / u = x

theorem fixedTopology (heat : Heat.Comparison) (body : Price.PackedBody programBody9) :
    FixedTopology := by
  obtain ⟨k,hk,w,hw⟩ := physical_range heat body fun l _ => Exact.relay_inputs l
  refine ⟨k,hk,w,fun u hu x hx hl => ?_⟩
  obtain ⟨H,hs,h1,h2,h3⟩ := hw u hu x hx hl
  exact ⟨H.withDirect 0,rfl,hs,by simpa using h1,by simpa using h2,h3⟩

/-- The same channel has halting degree under both power rules. -/
theorem FixedTopology.halting (h : FixedTopology) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : Wiring (ExactNode k),
      ∃ H : FullRelayChannel (ExactNode k), H.direct = 0 ∧ w.Fits H.toRelayChannel ∧
      H.capacity / Real.log 2 = digitSum quarterWeights Halts ∧
      H.averageCapacity / Real.log 2 = digitSum quarterWeights Halts ∧
      ¬ IsComputableReal (H.averageCapacity / Real.log 2) ∧
      HasRealDegree (H.capacity / Real.log 2) (setOracle Halts) ∧
      HasRealDegree (H.averageCapacity / Real.log 2) (setOracle Halts) := by
  obtain ⟨k,hk,w,hw⟩ := h
  obtain ⟨hl,hn,hd⟩ := quarterSum_degree
  have hp : 0 < digitSum quarterWeights Halts :=
    lt_of_le_of_ne (tsum_nonneg (digit_nonneg quarterWeights_pos Halts))
      (fun he => hn (he ▸ IsComputableReal.zero))
  obtain ⟨H,h0,hs,h1,h2,_⟩ := hw _ (Or.inr rfl) _ hp.le hl
  refine ⟨k,hk,w,H,h0,?_,h1,h2,?_,?_,?_⟩
  · simpa only [Wiring.atRate, Wiring.Fits,hp,and_true] using hs
  · rwa [h2]
  · rwa [h1]
  · rwa [h2]

theorem enumerated {ι : Type} [Fintype ι] (H : FullRelayChannel ι) {u : ℝ}
    (hu : UnitScale u) : LeftCE (H.capacity / u) := by
  rcases hu with rfl | rfl
  · rw [div_one]
    exact H.capacity_leftCE
  · exact H.capacity_bits_leftCE

def Attained (u x : ℝ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (H : FullRelayChannel ι), H.averageCapacity / u = x

theorem FixedTopology.classification (h : FixedTopology)
    {u : ℝ} (hu : UnitScale u) (x : ℝ) : Attained u x ↔ 0 ≤ x ∧ LeftCE x := by
  constructor
  · rintro ⟨ι,hi,H,rfl⟩
    rw [H.averageCapacity_eq_capacity]
    have hpos : 0 < u := by
      rcases hu with rfl | rfl
      · exact one_pos
      · exact Real.log_pos (by norm_num)
    exact ⟨div_nonneg (H.capacity_nonneg) hpos.le,enumerated H hu⟩
  · rintro ⟨hx,hl⟩
    obtain ⟨k,_,_,hw⟩ := h
    obtain ⟨H,_,_,_,ha,_⟩ := hw u hu x hx hl
    exact ⟨ExactNode k,inferInstance,H,ha⟩

theorem FixedTopology.degrees (h : FixedTopology)
    {u : ℝ} (hu : UnitScale u) (g : ℕ →. ℕ) :
    (∃ (ι : Type) (_inst : Fintype ι) (H : FullRelayChannel ι),
       HasRealDegree (H.averageCapacity / u) g) ↔
      ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g := by
  constructor
  · rintro ⟨ι,hi,H,hd⟩
    rw [H.averageCapacity_eq_capacity] at hd
    exact (leftCE_degree_iff g).mp ⟨_,enumerated H hu,hd⟩
  · rintro ⟨P,hP,h₁,h₂⟩
    obtain ⟨hl,hd⟩ := quarterSum_ce_degree hP
    obtain ⟨ι,hi,H,hx⟩ := (h.classification hu (digitSum quarterWeights P)).mpr
      ⟨tsum_nonneg (digit_nonneg quarterWeights_pos P),hl⟩
    refine ⟨ι,hi,H,?_⟩
    rw [hx]
    apply hasRealDegree_iff.mpr
    intro O
    rw [hasRealDegree_iff.mp hd O]
    exact ⟨fun h => h₂.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf]),
      fun h => h₁.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf])⟩

theorem FixedTopology.printers (h : FixedTopology) {u : ℝ} (hu : UnitScale u) (x : ℝ) :
    Attained u x ↔ ∃ c : Nat.Partrec.Code, NoUniform.Prints c x :=
  (h.classification hu x).trans (NoUniform.prints_iff x).symm

def RangeTheorem : Prop :=
  FixedTopology ∧
  (∀ u : ℝ, UnitScale u → ∀ x : ℝ, Attained u x ↔ 0 ≤ x ∧ LeftCE x) ∧
  (∀ u : ℝ, UnitScale u → ∀ g : ℕ →. ℕ,
    (∃ (ι : Type) (_inst : Fintype ι) (H : FullRelayChannel ι),
       HasRealDegree (H.averageCapacity / u) g) ↔
      ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g)

theorem range_of_fixed (h : FixedTopology) : RangeTheorem :=
  ⟨h,fun _ hu => h.classification hu,fun _ hu => h.degrees hu⟩

theorem range_of_packed (heat : Heat.Comparison) (body : Price.PackedBody programBody9) :
    RangeTheorem :=
  range_of_fixed (fixedTopology heat body)

end Networks.Manuscript

#print axioms Networks.Manuscript.range_of_packed
#print axioms Networks.Manuscript.FixedTopology.printers

#print axioms Networks.Manuscript.fixedTopology
#print axioms Networks.Manuscript.FixedTopology.halting
#print axioms Networks.Manuscript.FixedTopology.classification
#print axioms Networks.Manuscript.FixedTopology.degrees

