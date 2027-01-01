import Networks.BitPrinterBase
import Networks.MatrixCompilePacking
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-! The bit, packing and seed printers give every signed row with its
original multiplicity. Grouping by printer only changes the block order. -/

namespace Networks.BitPrinter

open MatrixPrinted MatrixRender MatrixSeed MatrixCompile

variable {d k n : ℕ}

private def combine {m n : ℕ} (i : Fin n) (j : Fin m) : Fin (m * n) :=
  ⟨m * i.val + j.val, calc
    m * i.val + j.val < m * (i.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left j.isLt _
    _ ≤ m * n := Nat.mul_le_mul_left _ i.isLt⟩

private theorem product_range (m n : ℕ) :
    List.finRange (m * n) = (List.finRange n).flatMap fun i =>
      (List.finRange m).map fun j => combine i j := by
  rw [← List.ofFn_id, List.ofFn_mul']
  simp only [List.ofFn_eq_map, List.flatMap_def, id_eq, combine]

private theorem combine_index (ell : Fin n) (r : Fin k) (j : Fin d) :
    combine (combine ell r) j = MatrixWord.index ell r j :=
  Fin.ext (MatrixWord.index_val ell r j).symm

private theorem bit_indices (d k n : ℕ) :
    List.finRange (d * (k * n)) = (List.finRange n).flatMap fun ell =>
      (block d k).map fun q => MatrixWord.index ell q.1 q.2 := by
  rw [product_range d, product_range k]
  simp only [List.flatMap_assoc, List.flatMap_map, block, List.map_flatMap, List.map_map,
    Function.comp_def, combine_index]

private theorem range_val (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem bit_index (ell : Fin n) (r : Fin k) (j : Fin d) :
    bitRow (MatrixWord.index ell r j) = bitRowAt ell.val r j := by
  simp only [bitRow, MatrixWord.index, Equiv.symm_apply_apply]

private theorem spell_cover (s : ListOfRows (d * (k * (n + 1)))) :
    spell s .cover = Packing.coverage d k s.L := by
  simp only [spell, Packing.coverage, sub, oneRow, mono, neg, List.ofFn_eq_map, range_val,
    List.map_map, Function.comp_def, List.cons_append, List.nil_append, Bool.not_false]

private theorem spell_singles (s : ListOfRows (d * (k * (n + 1)))) :
    ((List.ofFn fun i : Fin (d * (k * (n + 1))) =>
      [.symmetry i, .idempotence i, .commuteE i, .commuteD i, .commuteJ i, .pin i]).flatten.map
      (spell s)) = singles d k n := by
  simp only [List.ofFn_eq_map, ← List.flatMap_def]
  simp only [List.map_flatMap, List.map_cons,
    List.map_nil, bit_indices, List.flatMap_assoc, List.flatMap_map, spell, bit_index,
    MatrixWord.index_val, singles, range_val, unaryRows]

private theorem spell_pairs (s : ListOfRows (d * (k * (n + 1)))) :
    ((List.ofFn fun i : Fin (d * (k * (n + 1))) =>
      List.ofFn fun j : Fin (d * (k * (n + 1))) => .commute i j).flatten.map
      (spell s)) = pairs d k n := by
  simp only [List.ofFn_eq_map, ← List.flatMap_def]
  simp only [List.map_flatMap, List.map_map, Function.comp_def, bit_indices, List.flatMap_assoc, List.flatMap_map, spell, bit_index,
    pairs, range_val, ← List.map_eq_flatMap]

private theorem spell_digits (s : ListOfRows (d * (k * (n + 1)))) :
    ((List.ofFn fun j : Fin d => List.ofFn fun r : Fin k => .digit j r).flatten.map
      (spell s)) = digits d k n := by
  simp only [List.ofFn_eq_map, ← List.flatMap_def, List.map_flatMap, List.map_map,
    Function.comp_def, spell, bit_index, Fin.val_last, digits, ← List.map_eq_flatMap]

private theorem spell_decodes (s : ListOfRows (d * (k * (n + 1)))) :
    (List.ofFn fun i : Fin s.L => .decodeE i).map (spell s) =
      (List.range s.L).map (Packing.commutation d k) := by
  simp only [List.ofFn_eq_map, range_val, List.map_map, Function.comp_def, spell,
    Packing.commutation]

private theorem spell_seeds (s : ListOfRows (d * (k * (n + 1)))) :
    (List.ofFn fun i : Fin s.rows.length => .seed i).map (spell s) =
      s.rows.map seedRow := by
  rw [List.map_ofFn]
  exact List.ofFn_getElem_eq_map s.rows seedRow

theorem ordered_rows (s : ListOfRows (d * (k * (n + 1)))) :
    MatrixRender.rows s =
      (Packing.inverses d k ++ [Packing.coverage d k s.L]) ++
      singles d k n ++ pairs d k n ++ (List.range s.L).map (Packing.commutation d k) ++
      s.rows.map seedRow ++ digits d k n := by
  unfold MatrixRender.rows checks
  simp only [List.map_append, spell_singles, spell_pairs, spell_decodes, spell_seeds,
    spell_digits, List.map_cons, List.map_nil, spell_cover]
  rfl

private theorem reorder {α : Type} (a b c d e : List α) :
    (a ++ b ++ c ++ d ++ e).Perm (a ++ c ++ b ++ e ++ d) := by
  simp only [List.append_assoc]
  exact ((List.perm_append_comm_assoc b c (d ++ e)).trans
    ((List.perm_append_comm.append_left b).append_left c)).append_left a

theorem perm_rows (s : ListOfRows (d * (k * (n + 1)))) :
    (MatrixRender.rows s).Perm (Packing.rows d k s.L ++ rows d k n ++ s.rows.map seedRow) := by
  rw [ordered_rows]
  simpa only [Packing.rows, rows, List.append_assoc] using
    reorder (Packing.inverses d k ++ [Packing.coverage d k s.L])
      (singles d k n ++ pairs d k n) ((List.range s.L).map (Packing.commutation d k))
      (s.rows.map seedRow) (digits d k n)

theorem mem_rows_iff (s : ListOfRows (d * (k * (n + 1)))) (r : Row (Symbol d k)) :
    r ∈ MatrixRender.rows s ↔ r ∈ Packing.rows d k s.L ∨ r ∈ rows d k n ∨
      r ∈ s.rows.map seedRow := by
  rw [(perm_rows s).mem_iff, List.mem_append, List.mem_append, or_assoc]

end Networks.BitPrinter

#print axioms Networks.BitPrinter.perm_rows
#print axioms Networks.BitPrinter.mem_rows_iff
