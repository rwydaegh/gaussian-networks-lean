import Networks.MatrixTapePacked

/-! Common bit letters after appending the cyclic clock. -/
noncomputable section
namespace Networks.MatrixProgram.Tape
open Matrix Networks.MatrixSeed
open scoped Matrix
variable {a d k n B : ℕ} [NeZero B]
variable {s : ListOfRows (d * (k * (n + 1)))}

set_option maxHeartbeats 1000000 in
theorem packed_clock_B {T : ℕ} (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (j : Fin d) (r : Fin k) :
    reindexRingEquiv ℝ (tensorClockIndex a T (BitBasis d k B))
      (lift _ T (packedLetters h x P (.B j r))) =
      tensorRight (Fin (a*T)) (BitBasis d k B) (bitB x j r) := by
  dsimp only [packedLetters]
  exact tensorClock_bit (a := a) (T := T) (Ω := BitBasis d k B) (bitB x j r)

set_option maxHeartbeats 1000000 in
theorem packed_clock_C {T : ℕ} (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) (j : Fin d) (r : Fin k) :
    reindexRingEquiv ℝ (tensorClockIndex a T (BitBasis d k B))
      (lift _ T (packedLetters h x P (.C j r))) =
      tensorRight (Fin (a*T)) (BitBasis d k B) (bitC j r) := by
  dsimp only [packedLetters]
  exact tensorClock_bit (a := a) (T := T) (Ω := BitBasis d k B) (bitC (B := B) j r)

set_option maxHeartbeats 1000000 in
theorem packed_clock_U {T : ℕ} (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a)  :
    reindexRingEquiv ℝ (tensorClockIndex a T (BitBasis d k B))
      (lift _ T (packedLetters h x P .U)) =
      tensorRight (Fin (a*T)) (BitBasis d k B) (bitU d k B) := by
  dsimp only [packedLetters]
  exact tensorClock_bit (a := a) (T := T) (Ω := BitBasis d k B) (bitU d k B)

set_option maxHeartbeats 1000000 in
theorem packed_clock_Ua {T : ℕ} (h : n+1 ≤ B) (x : Fin B → Fin d × Fin k → Bool)
    (P : PackedSeed s (prefixBits h x) a) :
    reindexRingEquiv ℝ (tensorClockIndex a T (BitBasis d k B))
      (lift _ T (packedLetters h x P .Ua)) =
      tensorRight (Fin (a*T)) (BitBasis d k B) (bitU d k B)ᵀ := by
  change reindexRingEquiv ℝ (tensorClockIndex a T (BitBasis d k B))
    (lift _ T (bitLift a (BitBasis d k B) (bitU d k B))ᵀ) = _
  rw [bitLift_transpose]
  exact tensorClock_bit (a := a) (T := T) (Ω := BitBasis d k B) ((bitU d k B)ᵀ)

end Networks.MatrixProgram.Tape
