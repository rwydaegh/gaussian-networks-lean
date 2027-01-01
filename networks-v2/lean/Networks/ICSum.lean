import Networks.ICSumEffective
import Networks.ICSumStreams
import Networks.ICSumRange
import Networks.ICSumRename
import Networks.RangePhysical

/-!
Scalar Gaussian interference channels with independent messages. The lower
enumeration and the equality of the two power conventions hold for every
finite number of users. Realization needs only the physical core construction.
-/

namespace Networks.ICSum

/-- All rational gain matrices with unit powers give nonnegative left-c.e.
sum capacities. An energy ceiling on each word gives the same sum as the
average constraint. -/
theorem enumeration {ι : Type} [Fintype ι] (H : ScalarIC ι) (hpow : ∀ i, H.power i = 1)
    (u : ℝ) (hu : u = 1 ∨ u = Real.log 2) :
    H.sumCapacity = H.averageSumCapacity ∧ 0 ≤ H.sumCapacity / u ∧ LeftCE (H.sumCapacity / u) :=
  (effective H).enumerate hpow u hu

theorem classification {k : ℕ} {H₀ : ScalarIC (Fin k)} (hf : Range.DualFamily H₀) :
    ∀ u : ℝ, u = 1 ∨ u = Real.log 2 → ∀ A : ℝ,
      (0 ≤ A ∧ LeftCE A) ↔ ∃ H : ScalarIC (Option (Fin k)), (∀ i, H.power i = 1) ∧
        H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A := by
  intro u hu A
  constructor
  · exact fun h => realization hf u hu A h.1 h.2
  · rintro ⟨H,hp,rfl,_⟩
    exact (enumeration H hp u hu).2

/-- The number of users is chosen before the unit and target. The two
ingredients concern only the heat estimate and the fixed packing problem.
The scalar-channel conclusion uses no single-message relay realization. -/
theorem fixed_users (heat : Heat.Comparison) (body : Price.PackedBody Range.programBody9) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : ℝ, u = 1 ∨ u = Real.log 2 → ∀ A : ℝ,
      (0 ≤ A ∧ LeftCE A) ↔ ∃ H : ScalarIC (Fin n), (∀ i, H.power i = 1) ∧
        H.sumCapacity / u = A ∧ H.averageSumCapacity / u = A := by
  obtain ⟨k,_,H₀,hf⟩ := Range.dual_of_packed heat body
  refine ⟨k+1,Nat.succ_pos _,fun u hu A => ?_⟩
  constructor
  · intro h
    obtain ⟨H,hp,hs,ha⟩ := (classification hf u hu A).mp h
    let e : Option (Fin k) ≃ Fin (k+1) := Fintype.equivOfCardEq (by simp)
    obtain ⟨hs',ha'⟩ := H.sum_reindex e
    exact ⟨Price.reindex e H,fun i => hp (e.symm i),by rw [hs',hs],by rw [ha',ha]⟩
  · rintro ⟨H,hp,rfl,_⟩
    exact (enumeration H hp u hu).2

end Networks.ICSum

#print axioms Networks.ICSum.enumeration
#print axioms Networks.ICSum.classification
#print axioms Networks.ICSum.fixed_users
