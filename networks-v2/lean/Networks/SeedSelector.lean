import Networks.SeedCompiler
import Networks.SeedSelectorRows
import NativeEmitterPrimitives

/-! Emit a fixed-length word of membership bits for the signed triples.
The input length alone determines the complete ordered candidate list. -/

namespace Networks.SeedSelector

open SeedSigns
open Turing.MultiTapeTM ComputableInPolyTime
open HaltingLCS.ExplicitCompiler (tuples tuples_length mem_tuples_iff)
open HaltingLCS.NativeEmitterPrimitives (tuples_polytime)
open HaltingLCS.NativeRowSyntax (Table)
open HaltingLCS.NativeRowEmitter (rowEncoding tableEncoding)

private def signedRows (xs : List ℕ) : Table :=
  let i := xs.getD 0 0
  let j := xs.getD 1 0
  let k := xs.getD 2 0
  [(i, j, k, false), (i, j, k, true)]

/-- List all ordered triples of indices below the bound, each with both signs. -/
def candidates (B : ℕ) : List Triple := (tuples B 3).flatMap signedRows

theorem length_candidates (B : ℕ) : (candidates B).length = 2 * B ^ 3 := by
  simp [candidates, signedRows, List.length_flatMap, List.map_const', tuples_length, Nat.mul_comm]

private theorem signedRows_mem {i j k : ℕ} {b : Bool} :
    (i, j, k, b) ∈ signedRows [i, j, k] := by
  cases b <;> simp [signedRows]

theorem mem_candidates {B : ℕ} {r : Triple} :
    r ∈ candidates B ↔ r.1 < B ∧ r.2.1 < B ∧ r.2.2.1 < B := by
  constructor
  · intro hr
    obtain ⟨xs, hx, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hlen, hall⟩ := mem_tuples_iff.mp hx
    have hex : ∃ i j k, xs = [i, j, k] := by
      rcases xs with _ | ⟨i, _ | ⟨j, _ | ⟨k, xs⟩⟩⟩ <;> simp_all
    obtain ⟨i, j, k, rfl⟩ := hex
    have hi := hall i (by simp)
    have hj := hall j (by simp)
    have hk := hall k (by simp)
    have hr' : r = (i, j, k, false) ∨ r = (i, j, k, true) := by simpa [signedRows] using hr
    rcases hr' with rfl | rfl <;> exact ⟨hi, hj, hk⟩
  · rcases r with ⟨i, j, k, b⟩
    rintro ⟨hi, hj, hk⟩
    exact List.mem_flatMap.mpr
      ⟨[i, j, k], mem_tuples_iff.mpr ⟨rfl, by simpa using ⟨hi, hj, hk⟩⟩, signedRows_mem⟩

private theorem signedRows_polytime : ComputableInPolyTime signedRows (encList encUnary) tableEncoding := by
  have h (n : ℕ) : ComputableInPolyTime (fun xs : List ℕ => xs.getD n 0)
      (encList encUnary) encNat :=
    unary_to_binary.comp (listGetDWithInput id' (const n) 0)
  have hr (b : Bool) : ComputableInPolyTime (fun xs : List ℕ =>
      (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, b)) (encList encUnary) rowEncoding :=
    (h 0).prod ((h 1).prod ((h 2).prod (const b)))
  exact (hr false).cons' ((hr true).cons' (const []))

theorem candidates_polytime : ComputableInPolyTime candidates encUnary tableEncoding :=
  flatMapWithInput (tuples_polytime 3)
    (signedRows_polytime.comp (snd encUnary (encList encUnary)))

/-- The selected candidate rows, in the order used to emit the selector bits. -/
def selected (B : ℕ) (bits : List Bool) : List Triple :=
  ((candidates B).zip bits).filterMap fun p => if p.2 then some p.1 else none

theorem mem_selected {B : ℕ} {bits : List Bool} {r : Triple} :
    r ∈ selected B bits ↔ ∃ j : Fin (candidates B).length,
      (candidates B).get j = r ∧ bits[j.val]? = some true := by
  have h : r ∈ selected B bits ↔ (r, true) ∈ (candidates B).zip bits := by
    simp only [selected, List.mem_filterMap]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hs⟩
      cases b
      · simp at hs
      · have : a = r := by simpa using hs
        simpa [this] using hab
    · intro hr
      exact ⟨(r, true), hr, rfl⟩
  rw [h, List.mem_iff_getElem?]
  simp only [List.getElem?_zip_eq_some]
  constructor
  · rintro ⟨j, hr, hb⟩
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hr
    exact ⟨⟨j, hj⟩, he, hb⟩
  · rintro ⟨j, hr, hb⟩
    exact ⟨j.val, List.getElem?_eq_some_iff.mpr ⟨j.isLt, hr⟩, hb⟩

private def test (rows : Table) (r : Triple) : Bool :=
  rows.any fun a => decide (r = a)

private theorem test_true {rows : Table} {r : Triple} : test rows r = true ↔ r ∈ rows := by
  simp [test, List.any_eq_true]

private theorem test_polytime : ComputableInPolyTime (fun p : Table × Triple => test p.1 p.2)
    (encPair tableEncoding rowEncoding) encBool := by
  exact anyWith ((fst rowEncoding rowEncoding).decide_eq' (snd rowEncoding rowEncoding))
    (snd tableEncoding rowEncoding) (fst tableEncoding rowEncoding)

private def selector (B : ℕ) (rows : Table) : List Bool :=
  (candidates B).map (test rows)

private theorem selector_polytime :
    ComputableInPolyTime (fun p : ℕ × Table => selector p.1 p.2)
      (encPair encUnary tableEncoding) encBits := by
  let input := encPair encUnary tableEncoding
  exact mapToBitsWithInput (candidates_polytime.comp (fst encUnary tableEncoding))
    (test_polytime.comp (((snd encUnary tableEncoding).comp (fst input rowEncoding)).prod
      (snd input rowEncoding)))

private theorem selector_mem {B : ℕ} {rows : Table}
    (h : ∀ r ∈ rows, r ∈ candidates B) (r : Triple) :
    r ∈ selected B (selector B rows) ↔ r ∈ rows := by
  rw [mem_selected]
  constructor
  · rintro ⟨j, rfl, hj⟩
    simpa [selector, List.getElem?_eq_getElem j.isLt, test_true, List.get_eq_getElem] using hj
  · intro hr
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (h r hr)
    refine ⟨j, rfl, ?_⟩
    simpa [selector, test_true] using hr

/-- A bound on the number of indexed names that depends only on the input length. -/
def bound (C d n : ℕ) : ℕ := C * (n + 1) ^ d

theorem bound_pos {C d n : ℕ} (hC : 0 < C) : 0 < bound C d n := by
  unfold bound
  positivity

private theorem bound_polytime (C d : ℕ) :
    ComputableInPolyTime (fun word : List Bool => bound C d word.length) encBits encUnary := by
  have hBase := unary_add' length_bits (const 1)
  have hPow (k : ℕ) : ComputableInPolyTime
      (fun word : List Bool => (word.length + 1) ^ k) encBits encUnary := by
    induction k with
    | zero => simpa only [pow_zero] using (const (encIn := encBits) (encOut := encUnary) 1)
    | succ k ih =>
      simpa only [pow_succ] using unary_mul' ih hBase
  exact unary_mul' (const C) (hPow d)

private theorem promise_of_mem_iff {a b : Table} {gap : ℝ} {ok : Prop}
    (h : Promise a gap ok) (hs : ∀ r, r ∈ b ↔ r ∈ a) : Promise b gap ok := by
  constructor
  · intro hok
    obtain ⟨N, hN, P, hP, hyes⟩ := h.complete hok
    exact ⟨N, hN, P, hP, fun r hr t => hyes r ((hs r).mp hr) t⟩
  · intro hnot N hN P hP
    obtain ⟨r, hr, t, ht⟩ := h.sound hnot N hN P hP
    exact ⟨r, (hs r).mpr hr, t, ht⟩

/-- The selector length is fixed by the input length. A selected triple is
exactly an emitted constraint after the effective renumbering of variables. -/
theorem exists_emitter {W : List Bool → Prop} (hW : REPred W) :
    ∃ C d : ℕ, 0 < C ∧ ∃ emit : List Bool → List Bool,
      ComputableInPolyTime emit encBits encBits ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ word,
        (emit word).length = (candidates (bound C d word.length)).length ∧
        Promise (selected (bound C d word.length) (emit word)) gap (W word) := by
  obtain ⟨rows, hrows, gap, hgap, hPromise⟩ := SeedCompiler.exists_emitter hW
  obtain ⟨c, d, hSize⟩ := hrows.polyBounded_length.exists_le
  let C := 3 * c + 1
  let emit := fun word => selector (bound C d word.length) (compact (rows word))
  have hEmit : ComputableInPolyTime emit encBits encBits :=
    selector_polytime.comp ((bound_polytime C d).prod (compact_polytime.comp hrows))
  refine ⟨C, d, by dsimp [C]; omega, emit, hEmit, gap, hgap, fun word => ⟨?_, ?_⟩⟩
  · simp [emit, selector]
  · have hLen : (rows word).length ≤ c * (word.length + 1) ^ d :=
      (length_le_length_encList rowEncoding _).trans (hSize word)
    have hBound : 3 * (rows word).length ≤ bound C d word.length := by
      unfold bound C
      have h := Nat.mul_le_mul_left 3 hLen
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      exact h.trans (Nat.le_add_right _ _)
    have hCandidates : ∀ r ∈ compact (rows word), r ∈ candidates (bound C d word.length) := by
      intro r hr
      obtain ⟨hi, hj, hk⟩ := compact_bound hr
      exact mem_candidates.mpr ⟨hi.trans_le hBound, hj.trans_le hBound, hk.trans_le hBound⟩
    exact promise_of_mem_iff (promise_compact (promise_of_operator (hPromise word)))
      (selector_mem hCandidates)

end Networks.SeedSelector
