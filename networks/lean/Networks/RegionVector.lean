import Networks.Region
import Networks.Vector

/-!
Two obstructions to computing the operational region of a fixed vector
channel. Rates and supports are in nats per vector use.
-/

namespace Networks.Vector

variable {H : Capacity.Channel}

/-- A one-bit channel whose unique first rate is noncomputable has no
Hausdorff algorithm, even with its sum capacity given exactly. -/
theorem oneBit.not_computableRegion {a : ℝ} (h : oneBit H a)
    (hd : 0 < H.d) (ha : ¬ IsComputableReal a) : ¬ IsComputableRegion (region H) := by
  let p := (a, Real.log 2 - a)
  have hp : p ∈ {z ∈ region H | z.1 + z.2 = Real.log 2} := by
    rw [h.2]
    exact Set.mem_singleton _
  apply not_computableRegion_of_unique_maximizer (region_compact H hd) hp.1
  · intro z hz
    rw [hp.2, ← h.1]
    simpa only [one_mul, sumCapacity] using le_support H hd 1 1 hz
  · intro z hz he
    have hm : z ∈ {z ∈ region H | z.1 + z.2 = Real.log 2} := ⟨hz, he.trans hp.2⟩
    rw [h.2] at hm
    exact hm
  · exact fun h' => ha h'.1

/-- A fixed rational weight suffices for the obstruction. -/
theorem not_computableRegion_of_support (hd : 0 < H.d) (a b : ℚ)
    (hard : ¬ IsComputableReal (support H a b)) : ¬ IsComputableRegion (region H) :=
  fun h => hard (h.support (region_compact H hd) a b)

end Networks.Vector

#print axioms Networks.Vector.oneBit.not_computableRegion
#print axioms Networks.Vector.not_computableRegion_of_support
