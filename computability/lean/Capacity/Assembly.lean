import Capacity.Paper
import Capacity.Uniform

/-! From the one-use rational block data to a single uniform promise.
The only computations assumed here are on finite rational input data.
Neither the comparison threshold nor a rate is part of the channel input. -/
noncomputable section
namespace Capacity
open Nat.Partrec (Code)

/-- These are the outputs of the sparse projection construction before
choosing the scale. In particular no data depend on whether a run halts. -/
structure SparseGames (l : ℕ) (g : Code → Data l) (Δ : ℚ)
    (levels : ∀ d : ℕ, Fin d → Fin l) (bVals rVals : Finset ℚ) (w : ℕ) : Prop where
  dim : 0 < l
  parity : Even l
  gap : 0 < Δ
  game : ∀ c, (g c).Game c Δ
  sparse : ∀ c, Promise.Construction levels bVals rVals w (g c)
  comm : ∀ c, (g c).B = (g c).K * (g c).A - (g c).A * (g c).K
  skew : ∀ c, (g c).K.transpose = -(g c).K
  distinct : ∀ c i j, Uniform.levelsQ levels (l*(g c).m) i =
    Uniform.levelsQ levels (l*(g c).m) j → (g c).K i j = 0
  offset : ∃ a : Code → QCode, Computable a ∧ ∀ c, (a c).val = (g c).offset
  computable : ∀ s : ℚ, 0 < s → s ≤ 1 →
    Computable (fun c => ((g c).H s (Promise.xi l)).encode)

namespace SparseGames
variable {l w : ℕ} {g : Code → Data l} {Δ : ℚ}
    {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ}
    (h : SparseGames l g Δ levels bVals rVals w)
include h

theorem build {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (large : Uniform.bound l bVals rVals w ≤ C)
    (small : δ ≤ Uniform.radius l bVals rVals w) :
    Construction l g (Promise.xi l) Δ C δ := by
  have hξ : 0 < Promise.xi l := by
    have := h.dim
    unfold Promise.xi
    positivity
  refine ⟨h.dim, hξ, h.gap, hC, hδ, h.game, ?_, h.offset, ?_⟩
  · intro c
    exact ⟨⟨Uniform.levelsQ levels _, (h.sparse c).a_eq, Uniform.gap levels _,
      h.distinct c, ((h.sparse c).perturbConstant_le (h.comm c)).trans large⟩,
      h.comm c, h.skew c⟩
  · intro s hs hsδ hs1
    have h1 : s ≤ 1 := by exact_mod_cast hs1
    refine ⟨h.computable s hs h1,
      ⟨Promise.alphabet l s bVals rVals, w+1, Promise.fixed s levels, Promise.cross s⟩, ?_⟩
    intro c
    exact Promise.family (g c) s h.dim h.parity hs h1 (h.sparse c)
      ((h.sparse c).norm_F_le_one hs.le h1 (hsδ.le.trans small))

end SparseGames
end Capacity
