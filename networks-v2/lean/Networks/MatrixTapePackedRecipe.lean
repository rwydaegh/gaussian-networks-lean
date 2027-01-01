import Networks.MatrixTapePackedLocal
import Networks.MatrixRecipe

/-! Any common multiple of a level's seed-and-clock workspace suffices. -/

noncomputable section

namespace Networks.MatrixProgram.Tape

open Networks.MatrixSample Networks.MatrixPrinted

variable {Q κ : Type} {d k B n L : ℕ} [NeZero B]
variable {p : Fixed Q (Symbol d k) κ} {s : Seeds d k} {g : Names d}

/-- Choose the positive seed dimension before any repetition. Each multiple
of the resulting workspace size has an exact realization on the same
common bit basis. -/
theorem exists_level_of_perfect (runc : Runs p L s)
    (x : Fin B → Fin d × Fin k → Bool) (hB : n+1 ≤ B)
    (hperf : (s n).Perfect (prefixBits hB x)) :
    ∃ b, 0 < b ∧ ∀ size, b ∣ size → Nonempty (LocalLevel p L x n hB size) := by
  obtain ⟨b, hb, Z, hZ, hzrows, hzpins⟩ := hperf
  have hT : 0 < L*2^n := Nat.mul_pos runc.positive (by positivity)
  let _ : NeZero (L*2^n) := ⟨hT.ne'⟩
  refine ⟨((s n).L*b)*(L*2^n), Nat.mul_pos (Nat.mul_pos (s n).pos hb) hT, ?_⟩
  intro size hsize
  obtain ⟨r, hr⟩ := hsize
  have hshape : size = ((s n).L*(b*r))*(L*2^n) := by
    rw [hr]
    ac_rfl
  have hx : Nonempty (PackedSeed (s n) (prefixBits hB x) ((s n).L*(b*r))) :=
    pack_seed_amplify (s n) _ Z hZ hzrows hzpins r
  obtain ⟨P⟩ := hx
  rw [hshape]
  exact ⟨localLevelOfPacked (runc.admissible n) hB x P (runc.exact n)⟩

/-- Seed completeness provides exact levels for each named stream. -/
theorem exists_level (runc : Runs p L s) (complete : Complete g s)
    (i : ℕ) (hB : n+1 ≤ B) :
    ∃ b, 0 < b ∧ ∀ size, b ∣ size →
      Nonempty (LocalLevel p L (chunk g i k B) n hB size) :=
  exists_level_of_perfect runc (chunk g i k B) hB (perfect_prefix complete i hB)

end Networks.MatrixProgram.Tape

#print axioms Networks.MatrixProgram.Tape.exists_level_of_perfect
#print axioms Networks.MatrixProgram.Tape.exists_level
