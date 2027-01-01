import Networks.DoveSoftWireCore
import Networks.DoveSoftPair

/-! Approximate separation questions in the soft catalog. -/

namespace Networks.Dove.SoftFamily

open Capacity.Edge Contexts

noncomputable section

variable {V I : Type} [Fintype V] {n : I → ℕ}
variable (F : SoftFamily V I n) (N : ℕ) (r : V)

/-- Approximate annihilation supplies the same separating bit patterns as an exact zero product. -/
theorem separate_wire (hN : 4 ≤ N) (v w : V) (flip : Bool)
    (hkill : ∀ i, 64 * sqNorm ((if flip then 1 - F.X i v else F.X i v) * F.X i w) ≤ F.tol i) :
    ∃ W : BooleanWiring (D := F.catalog N r) (pairCoords v w),
      ∀ o, W.bit o true = true → W.bit o false = flip := by
  let bit (o : Bool × Bool) (b : Bool) : Bool :=
    if b then o.2 else if o.2 then flip else o.1
  have hcard : Fintype.card (Bool × Bool) ≤ N := by
    have hc : Fintype.card (Bool × Bool) = 4 := by decide
    rwa [hc]
  obtain ⟨W, hw⟩ := F.admit_soft_bits N r hcard (pairCoords v w) bit (by
    intro i
    obtain ⟨J, hJ⟩ := joint_separate_approx (F.proj i v) (F.proj i w) flip
    refine ⟨J, fun b o => ?_⟩
    cases b
    · exact (hJ false o).trans (hkill i)
    · exact (hJ true o).trans (hkill i))
  refine ⟨W, fun o => ?_⟩
  obtain ⟨a, ha⟩ := hw o
  rw [ha]
  change a.2 = true → (if a.2 then flip else a.1) = flip
  intro hab
  simp [hab]

theorem separates (hN : 4 ≤ N) (v w : V) (flip : Bool)
    (hkill : ∀ i, 64 * sqNorm ((if flip then 1 - F.X i v else F.X i v) * F.X i w) ≤ F.tol i) :
    (F.catalog N r).Separates v flip w := by
  obtain ⟨W, hw⟩ := F.separate_wire N r hN v w flip hkill
  refine ⟨W.question, ?_⟩
  intro o ho
  let a : ↥((F.catalog N r).fibre W.question) := ⟨o, ho⟩
  cases hbit : W.bit a true
  · exact Or.inr (by simpa [pairCoords, hbit, a] using W.opposite a true)
  · exact Or.inl (by simpa [pairCoords, hw a hbit, a] using W.opposite a false)

end
end Networks.Dove.SoftFamily
