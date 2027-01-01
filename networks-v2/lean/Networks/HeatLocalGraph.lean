import Networks.HeatInterface
import Networks.HeatLocal

/-! The local heat bounds with the directed graph's degree constant. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory Posterior LupinDiscrete
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {E : Finset (V × V)}

local instance : DecidableEq (V × Bool) := Classical.decEq _

/-- A sender lies in its own receiver set and in the receiver sets of
its outgoing neighbors. -/
theorem sender_cover_le (hE : Bounded Δ E) (j : V × Bool) :
    (Finset.univ.filter fun i => j ∈ senders E i).card ≤ Δ + 1 := by
  have he : (Finset.univ.filter fun i => j ∈ senders E i) =
      insert j.1 (outgoing E j.1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, senders, Finset.mem_product,
      neighborhood, Finset.mem_insert, mem_incoming, mem_outgoing, and_true]
    rw [eq_comm (a := j.1) (b := i)]
  rw [he]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hE.outdegree _) 1)

variable {A : V × Bool → Type} [∀ j, MeasurableSpace (A j)]
    [∀ j, MeasurableSingletonClass (A j)] {κ : Type*} [Fintype κ]

set_option maxHeartbeats 600000 in
theorem sum_senders_totalCorrelation_le (hE : Bounded Δ E)
    (μ : Measure (∀ j, A j)) [IsProbabilityMeasure μ]
    (hμ : ∃ T : Set (∀ j, A j), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) :
    (∑ i, (ScalarIC.totalCorrelation (μ.map (restrictWords (senders E i)))).toReal) ≤
      ((Δ + 1 : ℕ) : ℝ) * (ScalarIC.totalCorrelation μ).toReal :=
  local_totalCorrelation_le (senders E) (Δ + 1) (sender_cover_le hE) μ hμ

set_option maxHeartbeats 600000 in
theorem sum_senders_information_le (hE : Bounded Δ E) (T : ∀ j, Finset (A j))
    (w : κ → ℝ) (q : κ → (∀ j, Alphabet T j) → ℝ)
    (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hq : ∀ k, q k ∈ simplex (∀ j, Alphabet T j)) :
    (∑ i, LupinMixture.information w (fun k =>
      ((law (q k)).map (embed T)).map (restrictWords (senders E i)))) ≤
      ((Δ + 1 : ℕ) : ℝ) * (LupinMixture.information w
        (fun k => (law (q k)).map (embed T)) +
          (ScalarIC.totalCorrelation (LupinMixture.mix w
            (fun k => (law (q k)).map (embed T)))).toReal) :=
  local_information_le (senders E) (Δ + 1) (sender_cover_le hE) T w q hw hs hq

end Networks.Heat
