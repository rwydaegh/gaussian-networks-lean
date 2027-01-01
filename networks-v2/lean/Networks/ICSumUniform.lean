import Networks.ICSumVariable
import Networks.ICSumStreams

/-! A single pair of programs takes a user count and a rational gain matrix. -/

namespace Networks.ICSum

open Capacity Filter
open scoped Topology

/-- All input sizes, all rational matrices and both power constraints are
covered by the same algorithms. See `encode` for completeness of the input type. -/
theorem uniform_enumeration :
    ∃ (nats bits : Input × ℕ → QCode), Computable nats ∧ Computable bits ∧
      ∀ p : Input, (channel p).sumCapacity = (channel p).averageSumCapacity ∧
        Enum.StreamAt nats p (channel p).sumCapacity ∧
        Enum.StreamAt bits p ((channel p).sumCapacity / Real.log 2) ∧
        ∀ j, 0 ≤ (nats (p,j)).val ∧ 0 ≤ (bits (p,j)).val :=
  effectiveFamily.streams

/-- A direct formulation for a square matrix with exactly k users.
The witness includes both monotonicity and convergence in the real numbers. -/
theorem lower_names :
    ∃ f : Input × ℕ → QCode, Computable f ∧ ∀ (k : ℕ) (g : Fin k → Fin k → ℚ),
      ∃ rows : List (List QCode), channel (k,rows) = ScalarIC.unit g ∧
        (∀ j, 0 ≤ (f ((k,rows),j)).val) ∧
        Monotone (fun j => ((f ((k,rows),j)).val : ℝ)) ∧
        Tendsto (fun j => ((f ((k,rows),j)).val : ℝ)) atTop
          (𝓝 (ScalarIC.unit g).sumCapacity) ∧
        (ScalarIC.unit g).sumCapacity = (ScalarIC.unit g).averageSumCapacity := by
  obtain ⟨f,_,hf,_,hs⟩ := uniform_enumeration
  refine ⟨f,hf,fun k g => ?_⟩
  obtain ⟨rows,hrows⟩ := encode g
  obtain ⟨he,hf',_,hp⟩ := hs (k,rows)
  rw [hrows] at he hf'
  exact ⟨rows,hrows,fun j => (hp j).1,hf'.1,hf'.tendsto,he⟩

end Networks.ICSum

#print axioms Networks.ICSum.uniform_enumeration
#print axioms Networks.ICSum.lower_names
