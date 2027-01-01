import Networks.ExactMix
import Networks.ExactBroadcastAPI

/-! The decoder sums equal the sums of physical transmissions. -/

noncomputable section
namespace Networks.Exact.Wiring

open Letters.Channel
open scoped BigOperators Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (x : Node k (Fin k) → Space n)

theorem pair_mix (t i : Fin k) :
    (∑ j : Bool, ((if j then G.AtoHL t i else G.BtoHL t i : ℚ) : ℝ) •
      x (if j then .A t i else .B t i)) =
      (G.AtoHL t i : ℝ) • x (.A t i) + (G.BtoHL t i : ℝ) • x (.B t i) := by
  simp

theorem allB_mix :
    broadcastToX G (x .W) (fun t i => x (.B t i)) =
      (G.WtoX : ℝ) • x .W + ∑ t, ∑ i, (G.BtoX t i : ℝ) • x (.B t i) := by
  simp only [broadcastToX, xGains, Fintype.sum_option, Fintype.sum_prod_type, Option.elim]

theorem mix_X' :
    netMix x (gain H G g .X) = broadcastToX G (x .W) (fun t i => x (.B t i)) := by
  rw [mix_X, allB_mix]

theorem column_mix (t i : Fin k) :
    broadcastToU G t i (x .W) (x .J) (fun s => x (.B s i)) = side G x t i := by
  unfold broadcastToU side
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_option,
    Fintype.sum_option, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [uGains, Option.elim, add_sub_assoc]

theorem mix_U' (t i : Fin k) :
    netMix x (gain H G g (.U t i)) =
      H.signal (fun j => x (.E t j)) i +
        broadcastToU G t i (x .W) (x .J) (fun s => x (.B s i)) := by
  rw [mix_U, column_mix]

theorem mix_sink' :
    netMix x (sinkGain G g) =
      broadcastToSink G (fun t i => x (.D t i)) (fun t i => x (.Lout t i)) (x .Z)
        (if g = 0 then 0 else x .branch) := by
  rw [mix_sink]
  simp only [broadcastToSink, sinkGains, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_bool, Option.elim, Bool.false_eq_true, ite_true, ite_false]
  split <;> simp_all

end Networks.Exact.Wiring
