import Networks.MatrixCompileGateRow
import Networks.MatrixCompileDispatch
import Networks.SeedRows

/-! Emit the four tests of one gate from computed slot addresses and a
finite gate tag. -/

namespace Networks.MatrixCompile.GateRow

open Networks.MatrixProgram (Op)
open Networks.MatrixPrinted (Symbol)
open Networks.MatrixRender (seedRow)
open Networks.SeedCircuit
open Command

variable {κ : Type} [DecidableEq κ]

private def gatePatterns (reg : Operand → κ) (tag : ℕ) : List (SignedRow κ) :=
  SeedRows.branches.map fun bc => rename reg (pattern tag bc.1 bc.2)

private def emitBranches (d k : ℕ) (reg : Operand → κ) (loop scratch : κ) (tag : ℕ) :
    Command κ (Symbol d k) :=
  SeedRow.emitMany d k loop scratch (gatePatterns reg tag)

def program (d k : ℕ) (reg : Operand → κ) (loop scratch selector : κ) :
    Command κ (Symbol d k) :=
  dispatch selector ((List.range 6).map (emitBranches d k reg loop scratch))

def rows {m : ℕ} (C : Circuit m) (l d k : ℕ) (i : Fin C.n) : List (SignedRow (Symbol d k)) :=
  SeedRows.branches.map fun bc => seedRow (SeedRows.gateRow C l i bc.1 bc.2)

private theorem exec_emitBranches {m : ℕ} (C : Circuit m) (l d k : ℕ) (i : Fin C.n)
    {tag a b : ℕ} (ht : tag < 6) (ha : tag = 5 → a < m)
    (hg : C.gate i = SeedTableauArith.decode tag a b)
    (reg : Operand → κ) {loop scratch : κ} (hls : loop ≠ scratch)
    (hrl : ∀ r, reg r ≠ loop) (hrs : ∀ r, reg r ≠ scratch)
    (v : Values κ) (hv : ∀ r, v (reg r) = address tag m i.val a b r)
    (hl : v loop = 0) (hs : v scratch = 0) :
    ∃ xs, Exec (emitBranches d k reg loop scratch tag) v xs v ∧
      xs.filter Op.active = rowCodes (rows C l d k i) ∧
      xs.length ≤ 2000 * (m + C.n + l + 2) := by
  let L := m + C.n + l + 1
  let ps := gatePatterns reg tag
  have haddr : ∀ p ∈ ps, ∀ t ∈ p, ∀ j ∈ t.2, j ≠ loop ∧ j ≠ scratch ∧ v j ≤ L := by
    intro p hp t htp j hj
    obtain ⟨bc, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp htp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
    exact ⟨hrl r, hrs r, (hv r).trans_le (address_lt C l i ht ha hg r).le⟩
  have hsize : ∀ p ∈ ps, p.length ≤ 8 ∧ ∀ t ∈ p, t.2.length ≤ 3 := by
    intro p hp
    obtain ⟨bc, _, rfl⟩ := List.mem_map.mp hp
    exact rename_bounded reg (pattern_bounded tag bc.1 bc.2)
  obtain ⟨xs, he, hf, hb⟩ := SeedRow.exec_emitMany d k hls v hl hs ps L 8 3 haddr hsize
  have hrows : ps.map (SeedRow.rendered d k v) = rows C l d k i := by
    unfold ps gatePatterns rows
    rw [List.map_map]
    apply List.map_congr_left
    intro bc _
    change SeedRow.rendered d k v (rename reg (pattern tag bc.1 bc.2)) = _
    rw [rename, SeedRow.rendered_map, SeedRow.rendered_eq_seedRow (v ∘ reg)
      (pattern tag bc.1 bc.2) (slot C l i ht ha hg) (by intro t _ r _; exact (hv r).symm)]
    rw [← rename, pattern_eq_gateRow C l i ht ha hg]
  rw [hrows] at hf
  refine ⟨xs, he, hf, ?_⟩
  have hlen : ps.length = 4 := rfl
  rw [hlen] at hb
  change xs.length ≤ 2000 * (L+1)
  have heq : 4 * (8 * (7*(1+3*(2*L+1))+3*(1+3*3)+1)+1) =
      1344*L+1892 := by ring
  rw [heq] at hb
  exact hb.trans (by omega)

/-- The gate dispatch consumes the tag and emits exactly the four declared
branch tests, preserving all other counters. -/
theorem exec_program {m : ℕ} (C : Circuit m) (l d k : ℕ) (i : Fin C.n)
    {tag a b : ℕ} (ht : tag < 6) (ha : tag = 5 → a < m)
    (hg : C.gate i = SeedTableauArith.decode tag a b)
    (reg : Operand → κ) {loop scratch selector : κ} (hls : loop ≠ scratch)
    (hrl : ∀ r, reg r ≠ loop) (hrs : ∀ r, reg r ≠ scratch)
    (hrt : ∀ r, reg r ≠ selector) (hlt : loop ≠ selector) (hst : scratch ≠ selector)
    (v : Values κ) (hv : ∀ r, v (reg r) = address tag m i.val a b r)
    (hl : v loop = 0) (hs : v scratch = 0) (hsel : v selector = tag) :
    ∃ xs, Exec (program d k reg loop scratch selector) v xs (setReg v selector 0) ∧
      xs.filter Op.active = rowCodes (rows C l d k i) ∧
      xs.length ≤ 2006 * (m + C.n + l + 2) := by
  let w := setReg v selector 0
  have hval (r : Operand) : w (reg r) = address tag m i.val a b r := by
    simp [w, hrt r, hv r]
  have hwloop : w loop = 0 := by simp [w, hlt, hl]
  have hwscratch : w scratch = 0 := by simp [w, hst, hs]
  obtain ⟨xs, he, hf, hb⟩ := exec_emitBranches C l d k i ht ha hg reg hls hrl hrs w hval hwloop hwscratch
  let cs := (List.range 6).map (emitBranches d k reg loop scratch)
  have hc : v selector < cs.length := by simpa [cs, hsel] using ht
  have hlookup : cs[v selector] = emitBranches d k reg loop scratch tag := by
    simp [cs, hsel]
  have he' : Exec cs[v selector] w xs w := hlookup ▸ he
  refine ⟨_, exec_dispatch selector cs v hc he', ?_, ?_⟩
  · simp [hf, Op.active]
  · simp only [List.length_append, List.length_replicate]
    omega

end Networks.MatrixCompile.GateRow

#print axioms Networks.MatrixCompile.GateRow.exec_program
