import Networks.MatrixCompileGateEmit

/-! The compiler emits the circuit's rendered gate rows in seed-list order. -/

namespace Networks.MatrixCompile.GateRow

open Networks.MatrixRender (seedRow)
open Networks.SeedCircuit (Circuit)

/-- Rendering the gate section of the seed list preserves the gate order and
all four branch tests of each gate. -/
theorem rows_eq {m : ℕ} (C : Circuit m) (l d k : ℕ) :
    (SeedRows.gateRows C l).map (seedRow (d := d) (k := k)) =
      (List.finRange C.n).flatMap (fun i => rows C l d k i) := by
  simp only [SeedRows.gateRows, rows, List.map_flatMap, List.map_map, Function.comp_def]

/-- The order also agrees on the serialized tape, including row boundaries. -/
theorem rowCodes_eq {m : ℕ} (C : Circuit m) (l d k : ℕ) :
    rowCodes ((SeedRows.gateRows C l).map (seedRow (d := d) (k := k))) =
      (List.finRange C.n).flatMap (fun i => rowCodes (rows C l d k i)) := by
  rw [rows_eq]
  simp only [rowCodes, List.flatMap_assoc]

end Networks.MatrixCompile.GateRow

#print axioms Networks.MatrixCompile.GateRow.rows_eq
#print axioms Networks.MatrixCompile.GateRow.rowCodes_eq
