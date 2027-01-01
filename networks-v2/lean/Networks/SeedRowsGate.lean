import Networks.SeedRowsSyntax
import Networks.SeedCircuit

/-! Four possible parent-bit tests for each gate. Input gates equate the wire with
the external pin. Unused parent bits do not affect a row. -/

namespace Networks.SeedRows

open Networks.MatrixClock Networks.MatrixPrintWords Networks.SeedCircuit
open Networks.SeedRows.Polynomial

variable {m : ℕ}

private def wirePoly (C : Circuit m) (l : ℕ) (j : ℕ) : Polynomial (Slots m C.n l) :=
  if h : j < C.n then letter (wireSlot m l ⟨j, h⟩) else []

private def choicePoly {ι : Type*} (p : Polynomial ι) (b : Bool) : Polynomial ι :=
  if b then p else one.sub p

private theorem eval_wirePoly (C : Circuit m) {l N : ℕ} (Z : Slots m C.n l → Mat N) (j : ℕ) :
    eval Z (wirePoly C l j) = C.wire (wireAssignment Z) j := by
  by_cases h : j < C.n <;> simp [wirePoly, Circuit.wire, h, wireAssignment, eval]

private theorem eval_choicePoly {ι : Type*} {N : ℕ} (Z : ι → Mat N) (p : Polynomial ι) (b : Bool) :
    eval Z (choicePoly p b) = choice (eval Z p) b := by
  cases b <;> simp [choicePoly, choice]

def gateRow (C : Circuit m) (l : ℕ) (i : Fin C.n) (b c : Bool) : Polynomial (Slots m C.n l) :=
  let out := letter (wireSlot m l i)
  match C.gate i with
  | .input pin => out.sub (letter (pinSlot C.n l pin))
  | .const d => choicePoly out (!d)
  | .unary f a => (choicePoly out (!(f b))).mul (choicePoly (wirePoly C l a) b)
  | .binary f a d =>
    (choicePoly out (!(f b c))).mul
      ((choicePoly (wirePoly C l a) b).mul (choicePoly (wirePoly C l d) c))

noncomputable def gateTest (C : Circuit m) {l N : ℕ} (Z : Slots m C.n l → Mat N)
    (i : Fin C.n) (b c : Bool) : Mat N :=
  let out := wireAssignment Z i
  let wire := C.wire (wireAssignment Z)
  match C.gate i with
  | .input pin => out - Z (pinSlot C.n l pin)
  | .const d => choice out (!d)
  | .unary f a => choice out (!(f b)) * choice (wire a) b
  | .binary f a d => choice out (!(f b c)) * (choice (wire a) b * choice (wire d) c)

@[simp] theorem eval_gateRow (C : Circuit m) {l N : ℕ} (Z : Slots m C.n l → Mat N)
    (i : Fin C.n) (b c : Bool) : eval Z (gateRow C l i b c) = gateTest C Z i b c := by
  cases h : C.gate i <;>
    simp [gateRow, gateTest, h, wireAssignment, eval_choicePoly, eval_wirePoly]

private theorem choice_not {N : ℕ} (P : Mat N) (b : Bool) :
    choice P (!b) = 1 - choice P b := by
  cases b <;> simp [choice]

/-- At the actual Boolean branch, this is the residual used by the circuit error estimate.
For the input gate the row compares with the external projection slot. -/
theorem gateTest_correct (C : Circuit m) {l N : ℕ} (Z : Slots m C.n l → Mat N)
    (x : Fin m → Bool) (i : Fin C.n) :
    let tests := fun b c => gateTest C Z i b c
    match C.gate i with
    | .input j => tests false false = wireAssignment Z i - Z (pinSlot C.n l j)
    | .const _ => tests false false = C.residual x (wireAssignment Z) i
    | .unary _ a => tests (C.value x a) false = C.residual x (wireAssignment Z) i
    | .binary _ a d => tests (C.value x a) (C.value x d) = C.residual x (wireAssignment Z) i := by
  have he := C.eval_eq x i
  cases h : C.gate i <;>
    simp [gateTest, Circuit.residual, Circuit.correct, h, he, Gate.eval,
      Gate.parents, choice_not]

/-- The projections encoding a given Boolean value are zero and the identity. -/
noncomputable abbrev bitMatrix {N : ℕ} (b : Bool) : Mat N := if b then 1 else 0

private theorem choice_bitMatrix_ne {N : ℕ} {a b : Bool} (h : a ≠ b) :
    choice (bitMatrix (N := N) a) b = 0 := by
  cases a <;> cases b <;> simp_all [choice, bitMatrix]

private theorem choice_bitMatrix_not {N : ℕ} (b : Bool) :
    choice (bitMatrix (N := N) b) (!b) = 0 := by
  cases b <;> simp [choice, bitMatrix]

theorem gateTest_zero (C : Circuit m) {l N : ℕ} (Z : Slots m C.n l → Mat N)
    (x : Fin m → Bool)
    (hpin : ∀ j, Z (pinSlot C.n l j) = bitMatrix (x j))
    (hbits : ∀ i, wireAssignment Z i = bitMatrix (C.eval x i))
    (i : Fin C.n) (b c : Bool) : gateTest C Z i b c = 0 := by
  have hw (j : ℕ) : C.wire (wireAssignment Z) j = bitMatrix (C.value x j) := by
    by_cases h : j < C.n <;> simp [Circuit.wire, Circuit.value, h, hbits, bitMatrix]
  have hi := C.eval_eq x i
  cases h : C.gate i with
  | input pin => simp [gateTest, h, hi, Gate.eval, hpin, hbits]
  | const d => simp [gateTest, h, hi, Gate.eval, hbits, choice_bitMatrix_not]
  | unary f a =>
    by_cases ha : C.value x a = b
    · simp [gateTest, h, hi, Gate.eval, hbits, ha, choice_bitMatrix_not]
    · simp [gateTest, h, hw, choice_bitMatrix_ne (N := N) ha]
  | binary f a d =>
    by_cases ha : C.value x a = b
    · by_cases hd : C.value x d = c
      · simp [gateTest, h, hi, Gate.eval, hbits, ha, hd, choice_bitMatrix_not]
      · simp [gateTest, h, hw, choice_bitMatrix_ne (N := N) hd]
    · simp [gateTest, h, hw, choice_bitMatrix_ne (N := N) ha]

private theorem wirePoly_bounded (C : Circuit m) (l j : ℕ) : Bounded (wirePoly C l j) 1 1 := by
  unfold wirePoly
  split
  · exact Bounded.letter _
  · exact Bounded.empty.mono (by decide) (by decide)

private theorem choicePoly_bounded {ι : Type*} {p : Polynomial ι} (hp : Bounded p 1 1)
    (b : Bool) : Bounded (choicePoly p b) 2 1 := by
  cases b
  · exact (Bounded.one.mono (Nat.le_refl 1) (by decide)).sub hp
  · exact hp.mono (by decide) (Nat.le_refl 1)

theorem gateRow_bounded (C : Circuit m) (l : ℕ) (i : Fin C.n) (b c : Bool) :
    Bounded (gateRow C l i b c) 18 3 := by
  have ho := Bounded.letter (wireSlot m l i)
  cases h : C.gate i with
  | input pin =>
    simpa [gateRow, h] using (ho.sub (Bounded.letter (pinSlot C.n l pin))).mono
      (by decide : 2 ≤ 18) (by decide : 1 ≤ 3)
  | const d =>
    simpa [gateRow, h] using (choicePoly_bounded ho (!d)).mono
      (by decide : 2 ≤ 18) (by decide : 1 ≤ 3)
  | unary f a =>
    simpa [gateRow, h] using ((choicePoly_bounded ho (!(f b))).mul
      (choicePoly_bounded (wirePoly_bounded C l a) b)).mono
        (by decide : 4 ≤ 18) (by decide : 2 ≤ 3)
  | binary f a d =>
    simpa [gateRow, h] using ((choicePoly_bounded ho (!(f b c))).mul
      ((choicePoly_bounded (wirePoly_bounded C l a) b).mul
       (choicePoly_bounded (wirePoly_bounded C l d) c))).mono
        (by decide : 8 ≤ 18) (by decide : 3 ≤ 3)

end Networks.SeedRows
