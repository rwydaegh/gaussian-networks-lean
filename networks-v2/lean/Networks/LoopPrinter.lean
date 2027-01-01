import Networks.LoopPrinterCursor
import Networks.LoopPrinterBind

/-! A single finite counter program for the entire candidate part of the seed.
Its control graph, temporary registers and polynomial time bound are independent
of the input length. -/

namespace Networks.LoopPrinter

open MatrixCompile MatrixCompile.Command SeedSelector SeedTableau SeedRows
open MatrixProgram (Op)
open MatrixPrinted (Symbol)
open Turing Turing.MultiTapeTM

noncomputable section

variable {κ : Type} {K : ℕ} {S : Type} [Fintype S]

/-- Temporary arithmetic workspace, shared by all five addresses and all iterations. -/
def space (K : ℕ) (S : Type) [Fintype S] : ℕ :=
  workSize (addresses K S)

/-- Total number of ticks allowed for candidate generation. -/
def budget (K : ℕ) (S : Type) [Fintype S] : ℕ → ℕ :=
  totalCost (bindTime (addresses K S))

theorem budget_polynomial (K : ℕ) (S : Type) [Fintype S] :
    ∃ C q : ℕ, ∀ M, budget K S M ≤ C * (M + 1) ^ q :=
  totalCost_polynomial (bindTime_polynomial (addresses K S))

/-- The arithmetic body loads the three sign slots, output slot and sign bit. The
branch emits all four rows. Temporary storage is cleared before the cursor advances. -/
def program (d k K : ℕ) (S : Type) [Fintype S] (R : Register (space K S) ↪ κ) :
    Command κ (Symbol d k) :=
  cursor R (bind (addresses K S) (fun s => R (.source s))
    (fun f => R (.field f)) (fun i => R (.work i)) (branch d k R))

/-- The printed rows agree term by term and in order with the signed part of the
seed for the actual transducer tableau. The entire register file is restored. -/
theorem exec_program [DecidableEq S] [DecidableEq κ]
    (d k : ℕ) (tm : MultiTapeTM K Bool S)
    (R : Register (space K S) ↪ κ) (v : Values κ) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) (hv : Ready R v m T (wireCount (K + 1) S m T) B) :
    ∃ xs, Exec (program d k K S R) v xs v ∧
      xs.filter Op.active = rowCodes ((signRows m (candidateRows tm m T B hB)).map
        (MatrixRender.seedRow (d := d) (k := k))) ∧
      xs.length ≤ budget K S (m + T + wireCount (K + 1) S m T + B) := by
  let w := wireCount (K + 1) S m T
  let M := m + T + w + B
  rw [← tests_in_order]
  unfold program
  refine exec_cursor R _ v m T w B hv hB _ (iterationCost (bindTime (addresses K S)) M) ?_
  intro j u hu hf hw hp hs
  refine exec_bind (addresses K S) (fun s => R (.source s))
    (fun f => R (.field f)) (fun i => R (.work i)) (branch d k R) u M
    (2 + 100000 * (M + 1)) _ ?_ ?_ ?_ ?_ ?_ hf hw ?_ ?_
  · intro a b h
    exact Register.field.inj (R.injective h)
  · intro a b h
    exact Register.work.inj (R.injective h)
  · intro i j h
    cases R.injective h
  · intro i j h
    cases R.injective h
  · intro i j h
    cases R.injective h
  · intro i
    exact (congrFun hu i).trans_le (input_le hB j i)
  · intro x hx hrest
    have haddr (f : Field) : x (R (.field f)) = slots m (candidateAt tm m T B hB j) f := by
      rw [hx, hu]
      exact addresses_exact tm m T B hB j f
    have hp' := (hrest (R .power) (fun _ h => by cases R.injective h)).trans hp
    have hs' := (hrest (R .scratch) (fun _ h => by cases R.injective h)).trans hs
    obtain ⟨xs, he, ht, hlen⟩ :=
      exec_branch d k R x m (candidateAt tm m T B hB j) haddr hp' hs'
    refine ⟨xs, he, ht, hlen.trans ?_⟩
    change 2 + 100000 * (m + w + B + 1) ≤ 2 + 100000 * (M + 1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [M]; omega)) _

end

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.budget_polynomial
#print axioms Networks.LoopPrinter.exec_program
