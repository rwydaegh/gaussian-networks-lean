import Networks.CoreModel
import Networks.EnumOuterBook
import Mathlib.Algebra.Group.Fin.Basic

/-!
Coordinate shifts preserve all intra-code distances. For a fixed tuple of
outer messages, uniform shifts make the transmitted inner messages uniform
over all tuples and all blocks. Averaging selects one deterministic shift.
-/

noncomputable section

namespace Networks.ICSumCoding

open Letters.Operational
open scoped Classical

/-- Add an offset in a cyclic numbering of the alphabet. -/
def shift (M : Type) [Fintype M] [Nonempty M] (a : M) : Equiv.Perm M :=
  letI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin M).trans
    ((Equiv.addRight (Fintype.equivFin M a)).trans (Fintype.equivFin M).symm)

/-- Each transmitter shifts its own word independently in each block. -/
def shifted {ι : Type} {n B : ℕ} (u : ι → User n)
    (C : (i : ι) → Enum.OuterBook (u i).M B) (d : Fin B → ScalarIC.Messages u)
    (x : (i : ι) → ↥(C i).words) : Fin B → ScalarIC.Messages u :=
  fun b i => shift (u i).M (d b i) ((x i).val b)

theorem shift_comm (M : Type) [Fintype M] [Nonempty M] (a b : M) :
    shift M a b = shift M b a := by
  let : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  change (Fintype.equivFin M).symm (Fintype.equivFin M b + Fintype.equivFin M a) =
    (Fintype.equivFin M).symm (Fintype.equivFin M a + Fintype.equivFin M b)
  rw [add_comm]

private theorem mean_bound {D X : Type} [Fintype D] [Fintype X] [Nonempty D] [Nonempty X]
    (F : D → X → ℝ) (s : ℝ) (h : ∀ x, ∑ d, F d x = s) :
    ∃ d, (∑ x, F d x) / (Fintype.card X : ℝ) ≤ s / (Fintype.card D : ℝ) := by
  obtain ⟨d, _, hd⟩ := Finset.exists_min_image Finset.univ (fun j => ∑ x, F j x)
    Finset.univ_nonempty
  refine ⟨d, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  calc
    _ = ∑ _j : D, ∑ x, F d x := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : D, ∑ x, F j x := Finset.sum_le_sum hd
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [h]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- A deterministic choice works for the average over independent uniform
outer messages. The cost can include both decoding and power violations. -/
theorem exists_shift {ι : Type} [Fintype ι] {n B : ℕ} (u : ι → User n)
    (C : (i : ι) → Enum.OuterBook (u i).M B) (f : (Fin B → ScalarIC.Messages u) → ℝ) :
    ∃ d : Fin B → ScalarIC.Messages u,
      (∑ x : (i : ι) → ↥(C i).words, f (shifted u C d x)) /
        (Fintype.card ((i : ι) → ↥(C i).words) : ℝ) ≤
      (∑ w, f w) / (Fintype.card (Fin B → ScalarIC.Messages u) : ℝ) := by
  refine mean_bound (fun d x => f (shifted u C d x)) (∑ w, f w) ?_
  intro x
  let e : Equiv.Perm (Fin B → ScalarIC.Messages u) :=
    Equiv.piCongrRight (fun b => Equiv.piCongrRight (fun i =>
      shift (u i).M ((x i).val b)))
  have he (d : Fin B → ScalarIC.Messages u) : shifted u C d x = e d := by
    funext b i
    exact shift_comm (u i).M (d b i) ((x i).val b)
  simp_rw [he]
  exact Equiv.sum_comp e f

end Networks.ICSumCoding
