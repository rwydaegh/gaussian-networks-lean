import Networks.LoopPrinterAddress
import Networks.SeedExprCompileCore

/-! A bounded ascending cursor supplies valid tableau and selector addresses to the
arithmetic compiler. The other counters are restored at every iteration. -/

namespace Networks.LoopPrinter

open MatrixCompile MatrixCompile.Command SeedSelector SeedExprCompile
open MatrixProgram (Op)

variable {κ ι : Type} {n : ℕ}

def cursor (R : Register n ↪ κ) (body : Command κ ι) : Command κ ι :=
  forIndices (R .count) (R .remaining) (R (.source .index)) (R .scratch) body

/-- All live input counters are bounded by the sum of the four parameters. -/
theorem input_le {m T w B : ℕ} (hB : (candidates B).length ≤ T)
    (j : Fin (candidates B).length) (s : Source) :
    input m T w B j.val s ≤ m + T + w + B := by
  have hj := j.isLt.trans_le hB
  cases s <;> simp only [input] <;> omega

/-- Output the concatenation of the candidate tapes. Even an empty list leaves the
source counters unchanged and requires only the loop setup and final cleanup. -/
theorem exec_cursor [DecidableEq κ] (R : Register n ↪ κ) (body : Command κ ι)
    (v : Values κ) (m T w B : ℕ) (hv : Ready R v m T w B)
    (hB : (candidates B).length ≤ T)
    (tape : Fin (candidates B).length → List (Op ι)) (C : ℕ)
    (hbody : ∀ (j : Fin (candidates B).length) (u : Values κ),
      (u ∘ (fun s => R (.source s))) = input m T w B j.val →
      (∀ f, u (R (.field f)) = 0) →
      (∀ i, u (R (.work i)) = 0) →
      u (R .power) = 0 → u (R .scratch) = 0 →
      ∃ xs, Exec body u xs u ∧ xs.filter Op.active = tape j ∧ xs.length ≤ C) :
    ∃ xs, Exec (cursor R body) v xs v ∧
      xs.filter Op.active = (List.finRange (candidates B).length).flatMap tape ∧
      xs.length ≤ (m + T + w + B) * (C + 8) + 4 := by
  let ts (j : ℕ) := if h : j < (candidates B).length then tape ⟨j,h⟩ else []
  have hcount : v (R .count) = (candidates B).length := by
    rw [length_candidates]
    exact hv .count
  have hstep : ∀ j < v (R .count),
      let u := setReg (setReg v (R (.source .index)) j) (R .remaining) (v (R .count) - (j + 1))
      ∃ xs, Exec body u xs u ∧ xs.filter Op.active = ts j ∧ xs.length ≤ C := by
    intro j hj u
    rw [hcount] at hj
    rw [show ts j = tape ⟨j,hj⟩ by simp [ts, hj]]
    apply hbody ⟨j,hj⟩ u
    · funext s
      cases s <;> simp [u, setReg, R.injective.eq_iff, hv _, initial, input]
    · intro f
      simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · intro i
      simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · simp [u, setReg, R.injective.eq_iff, hv _, initial]
    · simp [u, setReg, R.injective.eq_iff, hv _, initial]
  obtain ⟨xs, he, ht, hlen⟩ :=
    exec_forIndices (count := R .count) (remaining := R .remaining)
      (index := R (.source .index)) (scratch := R .scratch)
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      (by simp [R.injective.eq_iff]) (by simp [R.injective.eq_iff])
      body v (hv .remaining) (hv (.source .index)) (hv .scratch) ts C hstep
  rw [hcount] at ht hlen
  refine ⟨xs, he, ht.trans (range_tape tape), hlen.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 4

def iterationCost (compute : ℕ → ℕ) (M : ℕ) : ℕ :=
  compute M + (2 + 100000 * (M + 1))

def totalCost (compute : ℕ → ℕ) (M : ℕ) : ℕ :=
  M * (iterationCost compute M + 8) + 4

theorem totalCost_polynomial {compute : ℕ → ℕ} (hc : PolynomialBound compute) :
    PolynomialBound (totalCost compute) := by
  open PolynomialBound in
    exact (identity.mul ((hc.add ((const 2).add
      ((const 100000).mul (identity.add (const 1))))).add (const 8))).add (const 4)

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.exec_cursor
