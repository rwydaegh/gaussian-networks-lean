import Networks.MatrixForbidden
import Networks.MatrixLanguage
import Networks.MatrixRepairDigit
import Networks.MatrixBound

/-! The forbidden-mass estimate with the digit-word indexing used by truncation. -/

noncomputable section

open scoped Matrix
open Classical Capacity Matrix Networks.MatrixClock Networks.MatrixTruncate
open Networks.MatrixAdmission Networks.MatrixPrinted

namespace Networks.MatrixForbidden

variable {N d k n : ℕ}

/-- Remove the admitted digit words and bound the remaining normalized mass
using the printed rows and the gap of the corresponding bit strings. -/
theorem forbidden_word_mass_le (g : ℕ → Fin d → QCode) (hd : 0 < d)
    (s : MatrixSeed.ListOfRows (d * (k * (n + 1)))) (C : ℝ)
    (gap : ∀ u, ¬ Language g (List.ofFn u) → s.Gap u C)
    (A : Symbol d k → Mat N) (a : ℝ) (htests : LevelTests (n := n) s A a)
    (r : MatrixRepair.Rounded (bits (n + 1) A) (A .E) a)
    (ambient : ℕ) (hambient : 0 < ambient) :
    (∑ w : Word d k (n + 1), if ∃ i, word k (n + 1) (g i) = w then 0
      else (r.wordPartition.proj w).trace / (ambient : ℝ)) ≤
      forbiddenFactor s C * printedFactor s ^ 2 * a ^ 2 / (ambient : ℝ) := by
  let bad := Finset.univ.filter (fun u : Fin (d * (k * (n + 1))) → Bool =>
    ¬ Language g (List.ofFn u))
  have hb (u : Fin (d * (k * (n + 1))) → Bool) (hu : u ∈ bad) : s.Gap u C :=
    gap u (Finset.mem_filter.mp hu).2
  have hh := forbidden_mass_le_of_tests s C bad hb htests.tests r ambient hambient
  have hn : (0 : ℝ) ≤ ambient := Nat.cast_nonneg _
  rw [div_pow, Real.sq_sqrt hn, ← mul_div_assoc] at hh
  refine le_trans (le_of_eq ?_) hh
  let f (u : Fin (d * (k * (n + 1))) → Bool) : ℝ :=
    if ¬ Language g (List.ofFn u) then (r.partition.proj u).trace / (ambient : ℝ) else 0
  have hs : (∑ u ∈ bad, (r.partition.proj u).trace / (ambient : ℝ)) = ∑ u, f u :=
    Finset.sum_filter (fun u => ¬ Language g (List.ofFn u))
      (fun u => (r.partition.proj u).trace / (ambient : ℝ))
  rw [hs, ← Equiv.sum_comp (MatrixWord.equiv d k (n + 1)) f]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : Language g (List.ofFn (MatrixWord.encode w)) ↔ ∃ i, word k (n + 1) (g i) = w :=
    MatrixAdmission.word_iff hd w
  change _ = if ¬ Language g (List.ofFn (MatrixWord.encode w))
    then (r.partition.proj (MatrixWord.encode w)).trace / (ambient : ℝ) else 0
  rw [hw]
  by_cases h : ∃ i, word k (n + 1) (g i) = w <;> simp [h, MatrixRepair.Rounded.wordPartition]

/-- Polynomial growth of the seed size and inverse gap suffices for
polynomial growth of the forbidden-word estimate. -/
theorem forbidden_coefficient_poly {m : ℕ → ℕ}
    (s : ∀ n, MatrixSeed.ListOfRows (m n)) (C : ℕ → ℝ)
    (hsize : MatrixBound.Poly fun n => ((s n).size : ℝ))
    (hC : MatrixBound.Poly C) :
    MatrixBound.Poly fun n => forbiddenFactor (s n) (C n) * printedFactor (s n) ^ 2 := by
  open MatrixBound in
  have hm : Poly (fun n => (m n : ℝ)) := hsize.mono (fun _ => Nat.cast_nonneg _) (by
    intro n
    exact_mod_cast (show m n ≤ (s n).size from
      (s n).slots.trans (by unfold MatrixSeed.ListOfRows.size; omega)))
  let P := MatrixBound.Poly
  have one : P (fun _ => 1) := MatrixBound.Poly.const 1 (by norm_num)
  have two : P (fun _ => 2) := MatrixBound.Poly.const 2 (by norm_num)
  have four : P (fun _ => 4) := MatrixBound.Poly.const 4 (by norm_num)
  have wide : P (fun _ => 1700) := MatrixBound.Poly.const 1700 (by norm_num)
  have hr : P (fun n => roundingFactor (m n) (s n).size) :=
    (two.mul (hm.add two)).mul ((two.mul hsize).add one)
  have hrow := (one.add (hr.mul hsize)).pow 2
  have hclaim := ((hsize.add hm).mul hrow)
  have hcover := (((one.add hsize).add ((hsize.pow 2).mul (hm.add one))).pow 2)
  have hupper := two.mul (((hsize.pow 2).mul ((hC.pow 2).mul hclaim)).add hcover)
  have hf : P (fun n => forbiddenFactor (s n) (C n)) :=
    hupper.mono (fun n => by unfold forbiddenFactor; positivity)
      (fun n => forbiddenFactor_le_size (s n) (C n))
  have hrepair : P (fun n => MatrixRepair.repairFactor (m n)) := by
    simpa [MatrixRepair.repairFactor, Nat.cast_add] using
      four.add (wide.mul ((hm.add one).pow 2))
  have hp : P (fun n => printedFactor (s n)) := (hsize.add four).mul hrepair
  exact hf.mul (hp.pow 2)

end Networks.MatrixForbidden

#print axioms Networks.MatrixForbidden.forbidden_word_mass_le
#print axioms Networks.MatrixForbidden.forbidden_coefficient_poly
