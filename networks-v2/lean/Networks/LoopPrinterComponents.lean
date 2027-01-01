import Networks.LoopPrinterPart
import Networks.LoopPrinter
import Networks.LoopPrinterComm
import Networks.MatrixCompilePacking

/-! Initial counters and time budgets for the packing equations, all wire pairs,
and all signed candidate rows at a level. -/

namespace Networks.LoopPrinter.Seed

open Networks.Seed (Plan)
open MatrixCompile MatrixPrinted
open SeedArith (Rep)
open SeedExprCompile (PolynomialBound)

noncomputable section

variable (d k : ℕ) (P : Plan)

def packing : Component (Symbol d k) where
  Reg := Packing.Register
  finite := inferInstanceAs (Fintype Packing.Register)
  dec := inferInstanceAs (DecidableEq Packing.Register)
  initial n i := if i = .slots then (P.tests (width d k n)).L else 0
  compute i := by
    cases i <;> first | exact slots_rep d k P | exact Rep.lit 0
  code R := Packing.program R d k
  output n := Packing.rows d k (P.tests (width d k n)).L
  cost n := 128 * ((P.tests (width d k n)).L + 1)^2
  poly := (PolynomialBound.const 128).mul
    (((poly_of_rep (slots_rep d k P)).add (PolynomialBound.const 1)).sq)
  run R v n hv := by
    have hz : Packing.Ready R v := fun i hi => (hv i).trans (if_neg hi)
    have hl : v (R .slots) = (P.tests (width d k n)).L := hv .slots
    obtain ⟨xs, he, ht, hb⟩ := Packing.exec_program R d k v hz
    rw [hl] at ht hb
    exact ⟨xs, he, ht, hb⟩

def commutations : Component (Symbol d k) where
  Reg := Comm.Register
  finite := inferInstanceAs (Fintype Comm.Register)
  dec := inferInstanceAs (DecidableEq Comm.Register)
  initial n := Comm.initial (width d k n) (P.program (width d k n)).n
  compute i := by
    cases i <;> first | exact width_rep d k | exact wires_rep d k P | exact Rep.lit 0
  code R := Comm.program d k R
  output n :=
    let m := width d k n
    (SeedRows.commRows m (P.program m).n (P.vars m)).map MatrixRender.seedRow
  cost n := Comm.budget (width d k n + (P.program (width d k n)).n)
  poly := poly_comp Comm.budget_polynomial
    (poly_of_rep ((width_rep d k).add (wires_rep d k P)))
  run R v n hv := Comm.exec_program d k R v (width d k n)
    (P.program (width d k n)).n (P.vars (width d k n)) hv

/-- A common parameter for the gate and candidate command budgets. -/
def sizeAt (n : ℕ) : ℕ :=
  let m := width d k n
  m + P.time m + (P.program m).n + P.vars m

theorem sizeAt_polynomial : PolynomialBound (sizeAt d k P) :=
  poly_of_rep ((((width_rep d k).add (time_rep d k P)).add (wires_rep d k P)).add
    (vars_rep d k P))

def signed : Component (Symbol d k) where
  Reg := LoopPrinter.Register (space P.k P.State)
  finite := inferInstanceAs (Fintype (LoopPrinter.Register (space P.k P.State)))
  dec := inferInstanceAs (DecidableEq (LoopPrinter.Register (space P.k P.State)))
  initial n :=
    let m := width d k n
    LoopPrinter.initial m (P.time m) (P.program m).n (P.vars m)
  compute i := by
    cases i with
    | source s =>
      cases s with
      | width => exact width_rep d k
      | time => exact time_rep d k P
      | wires => exact wires_rep d k P
      | bound => exact vars_rep d k P
      | index => exact Rep.lit 0
    | count => exact count_rep d k P
    | _ => exact Rep.lit 0
  code R := LoopPrinter.program d k P.k P.State R
  output n :=
    let m := width d k n
    (SeedRows.signRows m (P.rows m)).map MatrixRender.seedRow
  cost n := LoopPrinter.budget P.k P.State (sizeAt d k P n)
  poly := poly_comp (LoopPrinter.budget_polynomial P.k P.State) (sizeAt_polynomial d k P)
  run R v n hv := LoopPrinter.exec_program d k P.tm R v (width d k n)
    (P.time (width d k n)) (P.vars (width d k n)) (P.enough (width d k n)) hv

end
end Networks.LoopPrinter.Seed

#print axioms Networks.LoopPrinter.Seed.packing
#print axioms Networks.LoopPrinter.Seed.commutations
#print axioms Networks.LoopPrinter.Seed.signed
