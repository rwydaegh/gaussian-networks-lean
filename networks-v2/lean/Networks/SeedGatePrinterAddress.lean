import Networks.MatrixCompileGateRow
import Networks.SeedTableauArith
import Networks.LoopPrinterBind

/-! The three operands and the tag for one row of the time tableau.
The expressions use only the width, the time bound, and the current wire. -/

namespace Networks.SeedGatePrinter

open MatrixCompile MatrixCompile.Command SeedArith SeedTableau
open SeedTableauArith (gateTag gateLeft gateRight)
open Turing

inductive Source where
  | width | time | index
  deriving DecidableEq

inductive Field where
  | out | left | right | tag
  deriving DecidableEq

instance : Fintype Field where
  elems := {.out, .left, .right, .tag}
  complete x := by cases x <;> simp

def operand : GateRow.Operand → Field
  | .out => .out
  | .left => .left
  | .right => .right

inductive Register (n : ℕ) where
  | width | time | wires | index | remaining | loop | scratch | selector
  | field (f : Field)
  | work (i : Fin n)
  deriving Fintype, DecidableEq

def source {n : ℕ} : Source → Register n
  | .width => .width
  | .time => .time
  | .index => .index

def input (m T i : ℕ) : Source → ℕ
  | .width => m
  | .time => T
  | .index => i

def initial {n : ℕ} (m T w : ℕ) : Register n → ℕ
  | .width => m
  | .time => T
  | .wires => w
  | _ => 0

def Ready {κ : Type} {n : ℕ} (R : Register n ↪ κ) (v : Values κ) (m T w : ℕ) : Prop :=
  ∀ r, v (R r) = initial m T w r

noncomputable section

variable {K : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def formula (tm : MultiTapeTM K Bool S) (f : Field) (v : Source → ℕ) : ℕ :=
  let m := v .width
  let T := v .time
  let i := v .index
  let tag := gateTag tm m T i
  match f with
  | .tag => tag
  | .out => m + i
  | .left => GateRow.leftAddress tag m (gateLeft tm m T i)
  | .right => GateRow.rightAddress tag m (gateRight tm m T i)

private theorem formula_rep (tm : MultiTapeTM K Bool S) (f : Field) :
    Rep (id : (Source → ℕ) → Source → ℕ) (formula tm f) := by
  let v : (Source → ℕ) → Source → ℕ := id
  have hm := Rep.var (v := v) Source.width
  have hT := Rep.var (v := v) Source.time
  have hi := Rep.var (v := v) Source.index
  have ht := SeedTableauArith.gateTag_rep tm hm hT hi
  cases f with
  | tag => exact ht
  | out => exact hm.add hi
  | left =>
    have ha := SeedTableauArith.gateLeft_rep tm hm hT hi
    exact ht.ite_eq (Rep.lit 5) ha ((Rep.lit 2).ite_le ht (hm.add ha) (Rep.lit 0))
  | right =>
    have hb := hm.add (SeedTableauArith.gateRight_rep tm hm hT hi)
    apply (ht.ite_eq (Rep.lit 3) hb (ht.ite_eq (Rep.lit 4) hb (Rep.lit 0))).of_eq
    intro x
    simp only [formula, GateRow.rightAddress, v, id_eq]
    split_ifs <;> first | rfl | omega

def addresses (tm : MultiTapeTM K Bool S) (f : Field) : Expr Source :=
  (formula_rep tm f).choose

theorem addresses_exact (tm : MultiTapeTM K Bool S) (m T i : ℕ) (r : GateRow.Operand) :
    (addresses tm (operand r)).eval (input m T i) =
      GateRow.address (gateTag tm m T i) m i (gateLeft tm m T i) (gateRight tm m T i) r := by
  refine ((formula_rep tm (operand r)).choose_spec (input m T i)).trans ?_
  cases r <;> rfl

theorem addresses_tag (tm : MultiTapeTM K Bool S) (m T i : ℕ) :
    (addresses tm .tag).eval (input m T i) = gateTag tm m T i :=
  (formula_rep tm .tag).choose_spec (input m T i)

theorem tag_valid (tm : MultiTapeTM K Bool S) (m T i : ℕ) :
    gateTag tm m T i < 6 ∧ (gateTag tm m T i = 5 → gateLeft tm m T i < m) := by
  by_cases hi : i < m
  · simp [SeedTableauArith.fieldValue, gateCode, hi, SeedTableauArith.Field.inputValue]
  · simp only [SeedTableauArith.fieldValue, gateCode, ite_eq_right hi]
    rcases Cslib.Circuits.Boolean.Tableau.gateCode tm m T (i - m) with ⟨op, args⟩
    cases op with
    | const value => cases value <;> simp [SeedTableauArith.Field.read, SeedTableauArith.opTag]
    | not | and | or => simp [SeedTableauArith.Field.read, SeedTableauArith.opTag]

def space (tm : MultiTapeTM K Bool S) : ℕ := LoopPrinter.workSize (addresses tm)

end

end Networks.SeedGatePrinter

#print axioms Networks.SeedGatePrinter.addresses_exact
#print axioms Networks.SeedGatePrinter.tag_valid
