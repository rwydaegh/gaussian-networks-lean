import Networks.LoopPrinterIndex
import Networks.LoopPrinterPattern
import Networks.SeedArithWire
import Networks.SeedExprBranch
import Networks.SeedRows
import Networks.MatrixCompileRange

/-! Address arithmetic and the branch command for the signed candidate list. The outer
cursor counts both signs. Its quotient by two selects the ordered triple. -/

namespace Networks.LoopPrinter

open MatrixCompile MatrixCompile.Command SeedArith SeedSelector SeedTableau SeedRows
open MatrixProgram (Op)
open MatrixPrinted (Symbol)
open Turing Turing.MultiTapeTM

inductive Source where
  | width | time | wires | bound | index
  deriving DecidableEq

instance : Fintype Source where
  elems := {.width, .time, .wires, .bound, .index}
  complete x := by cases x <;> simp

inductive Field where
  | first | second | third | out | sign
  deriving DecidableEq

instance : Fintype Field where
  elems := {.first, .second, .third, .out, .sign}
  complete x := by cases x <;> simp

/-- Only the workspace size depends on the fixed transducer. -/
inductive Register (n : ℕ) where
  | source (s : Source)
  | field (f : Field)
  | work (i : Fin n)
  | count | remaining | power | scratch
  deriving Fintype, DecidableEq

def input (m T w B j : ℕ) : Source → ℕ
  | .width => m
  | .time => T
  | .wires => w
  | .bound => B
  | .index => j

def initial {n : ℕ} (m T w B : ℕ) : Register n → ℕ
  | .source s => input m T w B 0 s
  | .count => 2 * B ^ 3
  | _ => 0

def Ready {n : ℕ} {κ : Type} (R : Register n ↪ κ) (v : Values κ) (m T w B : ℕ) : Prop :=
  ∀ r, v (R r) = initial m T w B r

noncomputable section

variable {K : ℕ} {S : Type} [Fintype S]

private noncomputable def formula (K : ℕ) (S : Type) [Fintype S]
    (f : Field) (v : Source → ℕ) : ℕ :=
  let j := v .index
  let B := v .bound
  match f with
  | .first => v .width + v .wires + j / 2 / B / B
  | .second => v .width + v .wires + j / 2 / B % B
  | .third => v .width + v .wires + j / 2 % B
  | .out => v .width + outputIndex K S (v .width) (v .time) j (some true)
  | .sign => (decide (j % 2 = 1)).toNat

private theorem formula_rep (K : ℕ) (S : Type) [Fintype S] (f : Field) :
    Rep (id : (Source → ℕ) → Source → ℕ) (formula K S f) := by
  let v : (Source → ℕ) → Source → ℕ := id
  have hm := Rep.var (v := v) Source.width
  have hB := Rep.var (v := v) Source.bound
  have hj := Rep.var (v := v) Source.index
  have hbase := hm.add (Rep.var Source.wires)
  have hq := hj.div (Rep.lit 2)
  cases f with
  | first => exact hbase.add ((hq.div hB).div hB)
  | second => exact hbase.add ((hq.div hB).mod hB)
  | third => exact hbase.add (hq.mod hB)
  | out => exact hm.add (SeedArithWire.outputIndex_rep K S (some true) hm (Rep.var Source.time) hj)
  | sign => exact (hj.mod (Rep.lit 2)).eq (Rep.lit 1)

/-- The five arithmetic expressions depend only on the fixed machine. -/
def addresses (K : ℕ) (S : Type) [Fintype S] (f : Field) : Expr Source :=
  (formula_rep K S f).choose

def slots {w B : ℕ} (m : ℕ) (r : Candidate w B) : Field → ℕ
  | .first => m + w + r.i.val
  | .second => m + w + r.j.val
  | .third => m + w + r.k.val
  | .out => m + r.out.val
  | .sign => r.negative.toNat

/-- Evaluation gives the actual sign slots and final output-tape wire, including the
offsets of the pin and wire blocks in the seed. -/
theorem addresses_exact [DecidableEq S] (tm : MultiTapeTM K Bool S) (m T B : ℕ)
    (hB : (candidates B).length ≤ T) (j : Fin (candidates B).length) (f : Field) :
    (addresses K S f).eval (input m T (wireCount (K + 1) S m T) B j.val) =
      slots m (candidateAt tm m T B hB j) f := by
  refine ((formula_rep K S f).choose_spec
    (input m T (wireCount (K + 1) S m T) B j.val)).trans ?_
  have h := (candidateAt_triple tm m T B hB j).trans (get_candidates B j)
  simp only [Candidate.triple, Prod.mk.injEq] at h
  cases f with
  | first => rw [slots, h.1]; rfl
  | second => rw [slots, h.2.1]; rfl
  | third => rw [slots, h.2.2.1]; rfl
  | out => rw [slots, candidateAt_out]; rfl
  | sign => rw [slots, h.2.2.2]; rfl

variable {κ : Type} {n : ℕ}

def tests (d k m : ℕ) {w B : ℕ} (r : Candidate w B) : List (Op (Symbol d k)) :=
  rowCodes (((List.finRange 4).map (signRow m r)).map MatrixRender.seedRow)

def branch (d k : ℕ) (R : Register n ↪ κ) : Command κ (Symbol d k) :=
  let cmd := signProgram d k (R (.field .first)) (R (.field .second))
    (R (.field .third)) (R (.field .out)) (R .power) (R .scratch)
  SeedExprBranch.guardZero (R (.field .sign)) (cmd false) (cmd true)

/-- Test the sign without destroying it. Four row commands execute in either branch. -/
theorem exec_branch [DecidableEq κ] (d k : ℕ) (R : Register n ↪ κ) (v : Values κ)
    (m : ℕ) {w B : ℕ} (r : Candidate w B) (hf : ∀ f, v (R (.field f)) = slots m r f)
    (hp : v (R .power) = 0) (hs : v (R .scratch) = 0) :
    ∃ xs, Exec (branch d k R) v xs v ∧ xs.filter Op.active = tests d k m r ∧
      xs.length ≤ 2 + 100000 * (m + w + B + 1) := by
  let cmd := signProgram d k (R (.field .first)) (R (.field .second))
    (R (.field .third)) (R (.field .out)) (R .power) (R .scratch)
  have hd : ∀ i ∈ [R (.field .first), R (.field .second), R (.field .third), R (.field .out)],
      i ≠ R .power ∧ i ≠ R .scratch := by
    simp [R.injective.eq_iff]
  obtain ⟨xs, he, ht, hb⟩ := exec_signProgram d k _ _ _ _ _ _ _ v m r rfl
    (hf .first) (hf .second) (hf .third) (hf .out) hp hs
    (fun h => by cases R.injective h) hd
  have hcmd : (if v (R (.field .sign)) = 0 then cmd false else cmd true) = cmd r.negative := by
    rw [hf, slots]
    cases r.negative <;> rfl
  have ha := SeedExprBranch.exec_guardZero (R (.field .sign)) (cmd false) (cmd true) v
    (show Exec _ v xs v by rw [hcmd]; exact he)
  refine ⟨_, ha, ?_, ?_⟩
  · simpa only [List.filter_append, List.filter_replicate, Op.active, Bool.false_eq_true,
      ite_false, List.nil_append] using (show xs.filter Op.active = tests d k m r from ht)
  · rw [List.length_append, List.length_replicate]
    exact Nat.add_le_add (by split <;> decide) hb

/-- A natural cursor traverses the finite list in exactly its given order. -/
theorem range_tape {α : Type} {N : ℕ} (tape : Fin N → List α) :
    (List.range N).flatMap (fun j => if h : j < N then tape ⟨j, h⟩ else []) =
      (List.finRange N).flatMap tape := by
  have hr : (List.finRange N).map Fin.val = List.range N := by
    apply List.ext_getElem <;> simp
  rw [← hr, List.flatMap_map]
  simp

theorem tests_in_order [DecidableEq S] (d k : ℕ) (tm : MultiTapeTM K Bool S)
    (m T B : ℕ) (hB : (candidates B).length ≤ T) :
    (List.finRange (candidates B).length).flatMap
        (fun j => tests d k m (candidateAt tm m T B hB j)) =
      rowCodes ((signRows m (candidateRows tm m T B hB)).map
        (MatrixRender.seedRow (d := d) (k := k))) := by
  simp only [tests, rowCodes, signRows, candidateRows, List.flatMap_map,
    List.map_flatMap, List.flatMap_assoc]

end

end Networks.LoopPrinter

#print axioms Networks.LoopPrinter.addresses_exact
#print axioms Networks.LoopPrinter.exec_branch
