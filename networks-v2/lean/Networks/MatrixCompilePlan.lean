import Networks.MatrixCompileComplete
import Networks.LoopPrinterSeed

/-! A fixed finite controller for all levels of one seed construction. -/

namespace Networks.MatrixCompile

open Networks.MatrixSample (Printable)

theorem printable (d k : ℕ) (S : Seed.Plan) : Printable d k S := by
  let ρ := LoopPrinter.Seed.Register d k S
  let R := Complete.seedRegisters ρ
  let c := LoopPrinter.Seed.program d k S R Complete.input
  obtain ⟨C,q,hbudget⟩ := LoopPrinter.Seed.budget_polynomial d k S
  refine Complete.printable_of_seed d k S c C q (fun n => ?_)
  let v : Command.Values (Complete.Register ρ) := Complete.initial n
  have hn : v Complete.input = n := by simp [v, Complete.initial]
  have hv (i : ρ) : v (R i) = 0 := by
    simp [v, R, Complete.initial, Complete.input]
  have hd (i : ρ) : Complete.input ≠ R i := by
    simp [R, Complete.input]
  obtain ⟨xs, he, ht, hlen⟩ := LoopPrinter.Seed.exec_program d k S R Complete.input v n hn hv hd
  refine ⟨xs, v, he, ?_, ?_⟩
  · simpa only [Complete.seedRows, LoopPrinter.Seed.rows] using ht
  · exact hlen.trans ((hbudget n).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) q)))

end Networks.MatrixCompile

#print axioms Networks.MatrixCompile.printable
