import Networks.LoopPrinterComponents
import Networks.SeedGatePrinter

/-! A finite counter program initializes every register bank from the level and
prints the full packing and seed tests. Only its running time depends on the level. -/

namespace Networks.LoopPrinter.Seed

open Networks.Seed (Plan)
open MatrixCompile MatrixCompile.Command
open MatrixProgram (Op)
open MatrixPrinted (Symbol)
open SeedArith (Rep)
open Turing Turing.MultiTapeTM

noncomputable section

variable (d k : ℕ) (P : Plan)

/-- The gate phase runs on the machine with its explicit extra output tape. -/
def gates : Component (Symbol d k) where
  Reg := SeedGatePrinter.Register (SeedGatePrinter.space P.tm.outputToTape)
  finite := inferInstanceAs (Fintype (SeedGatePrinter.Register
    (SeedGatePrinter.space P.tm.outputToTape)))
  dec := inferInstanceAs (DecidableEq (SeedGatePrinter.Register
    (SeedGatePrinter.space P.tm.outputToTape)))
  initial n :=
    let m := width d k n
    SeedGatePrinter.initial m (P.time m) (P.program m).n
  compute i := by
    cases i with
    | width => exact width_rep d k
    | time => exact time_rep d k P
    | wires => exact wires_rep d k P
    | _ => exact Rep.lit 0
  code R := SeedGatePrinter.program d k P.tm.outputToTape R
  output n :=
    let m := width d k n
    (SeedRows.gateRows (P.program m) (P.vars m)).map MatrixRender.seedRow
  cost n := SeedGatePrinter.budget P.tm.outputToTape (sizeAt d k P n)
  poly := poly_comp (SeedGatePrinter.budget_polynomial P.tm.outputToTape) (sizeAt_polynomial d k P)
  run R v n hv := SeedGatePrinter.exec_program d k P.tm.outputToTape R v (width d k n)
    (P.time (width d k n)) (P.vars (width d k n)) hv

/-- Concatenate the four phases in packing and seed order. -/
def combined : Component (Symbol d k) :=
  (packing d k P).append (((commutations d k P).append (gates d k P)).append (signed d k P))

def rows (n : ℕ) : List (SignedRow (Symbol d k)) :=
  let t := P.tests (d * (k * (n + 1)))
  Packing.rows d k t.L ++ t.rows.map MatrixRender.seedRow

private theorem output_eq (n : ℕ) :
    (combined d k P).output n = rows d k P n := by
  let m := width d k n
  let render := MatrixRender.seedRow (d := d) (k := k)
    (L := m + (P.program m).n + P.vars m + 1)
  change Packing.rows d k (P.tests m).L ++
    (((SeedRows.commRows m (P.program m).n (P.vars m)).map render ++
      (SeedRows.gateRows (P.program m) (P.vars m)).map render) ++
      (SeedRows.signRows m (P.rows m)).map render) =
    Packing.rows d k (P.tests m).L ++
      ((SeedRows.commRows m (P.program m).n (P.vars m) ++
        SeedRows.gateRows (P.program m) (P.vars m)) ++
        SeedRows.signRows m (P.rows m)).map render
  rw [List.map_append, List.map_append]

abbrev Register := (combined d k P).Register

def budget := (combined d k P).budget

theorem budget_polynomial : ∃ C q : ℕ, ∀ n, budget d k P n ≤ C * (n+1)^q :=
  (combined d k P).budget_polynomial

variable {κ : Type}

def program (R : Register d k P ↪ κ) (level : κ) : Command κ (Symbol d k) :=
  (combined d k P).program R level

/-- Starting with the level in one register and the bank at zero, this command emits
the packing rows followed by the exact seed list. All registers are restored. -/
theorem exec_program [DecidableEq κ] (R : Register d k P ↪ κ) (level : κ)
    (v : Values κ) (n : ℕ) (hlevel : v level = n) (hv : ∀ i, v (R i) = 0)
    (hd : ∀ i, level ≠ R i) :
    ∃ xs, Exec (program d k P R level) v xs v ∧
      xs.filter Op.active = rowCodes (rows d k P n) ∧ xs.length ≤ budget d k P n := by
  rw [← output_eq d k P n]
  exact (combined d k P).exec_program R level v n hlevel hv hd

end
end Networks.LoopPrinter.Seed

#print axioms Networks.LoopPrinter.Seed.budget_polynomial
#print axioms Networks.LoopPrinter.Seed.exec_program
