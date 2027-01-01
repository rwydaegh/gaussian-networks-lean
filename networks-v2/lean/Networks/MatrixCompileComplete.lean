import Networks.MatrixPlan
import Networks.BitPrinter

/-! Composition of the packing and seed printer with the bit-test printer.
The component register sets are disjoint, apart from the shared read of
the input level. -/

namespace Networks.MatrixCompile.Complete

open Networks.MatrixProgram (Op)
open Networks.MatrixPrinted (Symbol)
open Networks.MatrixRender (seedRow)
open Networks.MatrixSample (Printable Printer)
open Command

abbrev Register (ρ : Type) := BitPrinter.Register ⊕ ρ

def input {ρ : Type} : Register ρ := .inl .level

def bitRegisters (ρ : Type) : BitPrinter.Register ↪ Register ρ :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def seedRegisters (ρ : Type) : ρ ↪ Register ρ :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

@[simp] theorem bitRegisters_apply (ρ : Type) (i : BitPrinter.Register) :
    bitRegisters ρ i = .inl i := rfl

@[simp] theorem seedRegisters_apply (ρ : Type) (i : ρ) :
    seedRegisters ρ i = .inr i := rfl

def initial {ρ : Type} [DecidableEq ρ] (n : ℕ) : Values (Register ρ) :=
  fun i => if i = input then n else 0

noncomputable def seedRows (d k : ℕ) (S : Seed.Plan) (n : ℕ) : List (SignedRow (Symbol d k)) :=
  let s := S.tests (d * (k * (n + 1)))
  Packing.rows d k s.L ++ s.rows.map seedRow

noncomputable def rows (d k : ℕ) (S : Seed.Plan) (n : ℕ) : List (SignedRow (Symbol d k)) :=
  BitPrinter.rows d k n ++ seedRows d k S n

theorem perm_rows (d k : ℕ) (S : Seed.Plan) (n : ℕ) :
    (MatrixRender.rows (MatrixSample.specialize d k S.tests n)).Perm (rows d k S n) := by
  let s := S.tests (d * (k * (n + 1)))
  have hp := BitPrinter.perm_rows (n := n) s
  have hswap : ((Packing.rows d k s.L ++ BitPrinter.rows d k n) ++ s.rows.map seedRow).Perm
      ((BitPrinter.rows d k n ++ Packing.rows d k s.L) ++ s.rows.map seedRow) :=
    List.perm_append_comm.append_right _
  simpa only [rows, seedRows, MatrixSample.specialize, s, List.append_assoc] using hp.trans hswap

/-- Compose a certified packing-and-seed command with the actual bit-test
program. A permutation accounts for their output order. -/
theorem printable_of_seed {ρ : Type} [Fintype ρ] [DecidableEq ρ] (d k : ℕ) (S : Seed.Plan)
    (seed : Command (Register ρ) (Symbol d k)) (C q : ℕ)
    (hseed : ∀ n, ∃ xs w, Exec seed (initial n) xs w ∧
      xs.filter Op.active = rowCodes (seedRows d k S n) ∧ xs.length ≤ C * (n+2)^q) :
    Printable d k S := by
  let c := (BitPrinter.program (bitRegisters ρ) d k).seq seed
  obtain ⟨Cb, hbits⟩ := BitPrinter.exec_program (bitRegisters ρ) d k
  refine ⟨Register ρ, inferInstance, inferInstance, c, input, ?_⟩
  refine ⟨rows d k S, Cb + C, max 3 q, perm_rows d k S, fun n => ?_⟩
  let v : Values (Register ρ) := initial n
  have hv : BitPrinter.Ready (bitRegisters ρ) v := by
    intro i hi
    simp [v, initial, input, hi]
  have hi : v (bitRegisters ρ .level) = n := by simp [v, initial, input]
  obtain ⟨xs, hx, hxf, hxl⟩ := hbits v hv
  obtain ⟨ys, w, hy, hyf, hyl⟩ := hseed n
  rw [hi] at hxf hxl
  refine ⟨xs ++ ys, w, hx.seq hy, ?_, ?_⟩
  · simp [rows, rowCodes, hxf, hyf]
  · have hx' : xs.length ≤ Cb * (n+2)^(max 3 q) :=
      hxl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hy' : ys.length ≤ C * (n+2)^(max 3 q) :=
      hyl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    rw [List.length_append, Nat.add_mul]
    exact Nat.add_le_add hx' hy'

end Networks.MatrixCompile.Complete

#print axioms Networks.MatrixCompile.Complete.printable_of_seed
