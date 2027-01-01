import Networks.ExactRates
import Networks.Restriction
import Networks.CoreModel

/-! Core codes at the rounded packet lengths for the exact relay construction. -/

namespace Networks.Exact

open Letters.Operational

/-- At arbitrarily large block lengths, the rounded core alphabets admit a
unit-power code with the prescribed joint error bound. -/
theorem exists_roundPacket_core {k : ℕ} (H : ScalarIC (Fin k)) {r : Fin k → ℝ}
    {a d J Q s ε : ℝ} (hpower : ∀ i, H.power i = 1) (hr : r ∈ H.region)
    (hrpos : ∀ i, 0 < r i) (hs : 0 < s) (hs₁ : s < 1) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : Fin k → User n,
      (∀ i, (u i).energy 1) ∧
      (∀ i, Fintype.card (u i).M = 2 ^ (roundPacket n s a d r J Q).core i) ∧
      H.jointError u ≤ ε := by
  have hbackoff (i : Fin k) : s * r i < r i := by
    simpa using mul_lt_mul_of_pos_right hs₁ (hrpos i)
  obtain ⟨n, hn, hN, u, hu, hsize, herr⟩ :=
    H.exact_core (r := fun i => s * r i) hr
      (fun i => ⟨(mul_pos hs (hrpos i)).le, (hbackoff i).le, fun _ => hbackoff i⟩) hε N
  exact ⟨n, hn, hN, u, fun i => by simpa [hpower i] using hu i, hsize, herr⟩

end Networks.Exact
