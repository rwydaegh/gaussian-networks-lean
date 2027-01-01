import Networks.GameFamily
import Networks.GameLossBound
import Networks.GameDegree
import Networks.GraphFillers

/-! Relabel an occurrence test by finite ordinals for the effective graph
constructor. All loss denominators refer to the measurement dimension. -/

noncomputable section
namespace Networks.Game
open Capacity GameLoss GamePorts Packing Expansion.Projection
open scoped Classical

variable {d n : ℕ} {κ : ℝ} (P : PortData 16 d κ)
  (e : Point P ≃ Fin (Fintype.card (Point P)))

abbrev Count := Fintype.card (Point P)

def packingTest : Test (Fin (Count P)) (fun _ => Fin 16) 32 where
  H := Finset.univ.filter fun v => RawAdj P (e.symm v.1) (e.symm v.2)
  loopless := by
    intro x h
    exact (Finset.mem_filter.mp h).2.1 rfl
  forbidden x y := Finset.univ.filter fun ab => RawBad P (e.symm x) (e.symm y) ab.1 ab.2
  color x := hue P (e.symm x)
  injective x := hue_injective P (e.symm x)
  distinct x y _ a b h := hue_distinct P ((Finset.mem_filter.mp h).2)

theorem degree_bound : (packingTest P e).Degree (d + 1) := by
  simpa only [Test.Degree, packingTest, Count] using GamePorts.degree P e

theorem loss_eq (F : Fin (Count P) → Fin 16 → Assignment (Fin n)) :
    (packingTest P e).loss F = simple P (fun p a => (F (e p) a).val) := by
  let f := Equiv.prodCongr e e
  unfold Test.loss simple
  simp only [packingTest, Finset.sum_filter, overlap, Edge.tau, Fintype.card_fin,
    Finset.sum_div, ite_div, zero_div]
  rw [← f.sum_comp]
  simp only [f, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply]

private theorem orthogonal_of_complete (hn : 0 < n) (Q : Fin 16 → Assignment (Fin n))
    (h : ∑ a, (Q a).val = 1) (a b : Fin 16) (hab : a ≠ b) :
    (Q a).val * (Q b).val = 0 := by
  have he : ∑ i ∈ Finset.univ.erase a, overlap (Q a) (Q i) = 0 := by
    have hh := Finset.sum_erase_add (s := Finset.univ)
      (fun i => overlap (Q a) (Q i)) (Finset.mem_univ a)
    have hfull : (∑ i, overlap (Q a) (Q i)) = overlap (Q a) (Q a) := by
      simp only [overlap, Edge.tau, ← Finset.sum_div, ← Matrix.trace_sum,
        ← Finset.mul_sum, h, mul_one, (Q a).property.2]
    rw [hfull] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => overlap_nonneg (Q a) (Q i))).mp
    he b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  rw [overlap_eq] at hz
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact GraphFillers.matrix_zero_of_sqNorm_zero _ hz

theorem packing_yes (h : P.Perfect) : ∃ k : ℕ, 0 < k ∧
    ∃ F : Fin (Count P) → Fin 16 → Assignment (Fin k), PVM F ∧ (packingTest P e).loss F = 0 := by
  obtain ⟨k, hk, Q, hp, hc, hz⟩ := exists_zero_of_perfect P h
  let F : Fin (Count P) → Fin 16 → Assignment (Fin k) := fun x a => ⟨Q (e.symm x) a, hp _ _⟩
  have hs (x) : ∑ a, (F x a).val = 1 := hc _
  refine ⟨k, hk, F, ⟨hs, fun x => orthogonal_of_complete hk (F x) (hs x)⟩, ?_⟩
  rw [loss_eq]
  simp only [F, Equiv.symm_apply_apply]
  exact le_antisymm ((simple_le_total P Q hp).trans_eq hz) (simple_nonneg P Q hp)

theorem packing_no {v : ℝ} (hκ : 0 < κ) (hv : 0 < v) (hs : P.Sound v)
    (hn : 0 < n) (F : Fin (Count P) → Fin 16 → Assignment (Fin n)) (hf : PVM F) :
    gap κ v / (d + 1 : ℝ) * Count P ≤ (packingTest P e).loss F := by
  let Q := fun p a => (F (e p) a).val
  have hp (p a) : Edge.IsProjection (Q p a) := (F _ _).property
  have hc (p) : ∑ a, Q p a = 1 := hf.1 _
  have h := (total_ge_of_sound P hκ hv hs hn Q hp hc).trans (total_le_simple P Q hp hc)
  rw [loss_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (d + 1 : ℝ)]
  exact h

end Networks.Game

#print axioms Networks.Game.packing_yes
#print axioms Networks.Game.packing_no
