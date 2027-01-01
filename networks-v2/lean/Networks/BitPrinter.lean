import Networks.BitPrinterCatalogue
import Networks.BitPrinterLoop
import Networks.BitPrinterSlot
import Networks.BitPrinterSpell

/-! A fixed counter program for all the bit rows of a level. The two
variable loops enumerate digit positions. The bit and coordinate loops
are finite and are unrolled when the command is constructed. -/

namespace Networks.BitPrinter

open MatrixCompile MatrixCompile.Command MatrixProgram MatrixPrinted MatrixRender

inductive Register where
  | level | count | constant | outer | remOuter | inner | remInner | pin | factor | power | scratch
  deriving DecidableEq

instance : Fintype Register where
  elems := {.level, .count, .constant, .outer, .remOuter, .inner, .remInner, .pin, .factor,
    .power, .scratch}
  complete x := by cases x <;> simp

variable {κ : Type} (R : Register ↪ κ) {d k : ℕ}

abbrev Ready (v : Values κ) : Prop :=
  ∀ i : Register, i ≠ .level → v (R i) = 0

private def unaryVars : Bool → κ
  | false => R .outer
  | true => R .pin

private def pairVars : Bool → κ
  | false => R .outer
  | true => R .inner

private def singleCmd (q : Fin k × Fin d) : Command κ (Symbol d k) :=
  withSlot (R .outer) (R .pin) (R .factor) (R .power) (R .scratch)
    (d*k) (d*q.1.val+q.2.val)
    (emitPatterns (unaryVars R) (R .power) (R .scratch) (unary q.1 q.2))

private def pairCmd (q q' : Fin k × Fin d) : Command κ (Symbol d k) :=
  emitPatterns (pairVars R) (R .power) (R .scratch) (pair q.1 q.2 q'.1 q'.2)

private def digitCmd (j : Fin d) (r : Fin k) : Command κ (Symbol d k) :=
  emitPatterns (fun _ => R .level) (R .power) (R .scratch) (last r j)

private def outerLoop {ι : Type} (body : Command κ ι) : Command κ ι :=
  forIndices (R .count) (R .remOuter) (R .outer) (R .scratch) body

private def innerLoop {ι : Type} (body : Command κ ι) : Command κ ι :=
  forIndices (R .count) (R .remInner) (R .inner) (R .scratch) body

private def checksCmd (d k : ℕ) : Command κ (Symbol d k) :=
  .seq (.seq (outerLoop R (batch (singleCmd R) (block d k)))
    (outerLoop R (batch (fun q => innerLoop R (batch (pairCmd R q) (block d k))) (block d k))))
    (batch (fun j => batch (digitCmd R j) (List.finRange k)) (List.finRange d))

/-- The input register contains the last digit position. The auxiliary
count register holds the number of positions during both loops. -/
def program (d k : ℕ) : Command κ (Symbol d k) :=
  withSlot (R .level) (R .count) (R .constant) (R .power) (R .scratch) 1 1 (checksCmd R d k)

private structure Start (n : ℕ) (_ : Unit) (v : Values κ) : Prop where
  level : v (R .level) = n
  count : v (R .count) = n+1
  outer : v (R .outer) = 0
  remOuter : v (R .remOuter) = 0
  inner : v (R .inner) = 0
  remInner : v (R .remInner) = 0
  pin : v (R .pin) = 0
  factor : v (R .factor) = 0
  power : v (R .power) = 0
  scratch : v (R .scratch) = 0

private structure Outer (n : ℕ) (x : Unit × ℕ) (v : Values κ) : Prop where
  count : v (R .count) = n+1
  outer : v (R .outer) = x.2
  le : x.2 ≤ n
  inner : v (R .inner) = 0
  remInner : v (R .remInner) = 0
  pin : v (R .pin) = 0
  factor : v (R .factor) = 0
  power : v (R .power) = 0
  scratch : v (R .scratch) = 0

private structure Inner (n : ℕ) (x : (Unit × ℕ) × ℕ) (v : Values κ) : Prop where
  outer : v (R .outer) = x.1.2
  le : x.1.2 ≤ n
  inner : v (R .inner) = x.2
  le' : x.2 ≤ n
  power : v (R .power) = 0
  scratch : v (R .scratch) = 0

private theorem reg_ne {i j : Register} (h : i ≠ j) : R i ≠ R j :=
  fun eq => h (R.injective eq)

variable [DecidableEq κ]

private theorem prints_outer {ι : Type} {e : ℕ} {a : Command κ ι}
    {out : ℕ → Unit × ℕ → List (SignedRow ι)} (h : Prints (Outer R) e a out) :
    Prints (Start R) (e+1) (outerLoop R a)
      (fun n x => (List.range (n+1)).flatMap fun i => out n (x,i)) := by
  refine prints_indices (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) ?_ ?_ h
  · exact fun _ _ _ hv => ⟨hv.count, hv.remOuter, hv.outer, hv.scratch⟩
  · intro n x v hv i hi
    constructor <;> simp [setReg, R.injective.eq_iff, hi, hv.count, hv.inner, hv.remInner,
      hv.pin, hv.factor, hv.power, hv.scratch]

private theorem prints_inner {ι : Type} {e : ℕ} {a : Command κ ι}
    {out : ℕ → (Unit × ℕ) × ℕ → List (SignedRow ι)} (h : Prints (Inner R) e a out) :
    Prints (Outer R) (e+1) (innerLoop R a)
      (fun n x => (List.range (n+1)).flatMap fun i => out n (x,i)) := by
  refine prints_indices (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) ?_ ?_ h
  · exact fun _ _ _ hv => ⟨hv.count, hv.remInner, hv.inner, hv.scratch⟩
  · intro n x v hv i hi
    constructor <;> simp [setReg, R.injective.eq_iff, hi, hv.outer, hv.le, hv.power, hv.scratch]

private theorem prints_digit (j : Fin d) (r : Fin k) :
    Prints (Start R) 1 (digitCmd R j r)
      (fun n _ => [sub (twice (atom (.T j r))) (bitRowAt n r j)]) := by
  obtain ⟨C,h⟩ := exec_emitPatterns (fun _ => R .level) (R .power) (R .scratch)
    (reg_ne R (by decide)) (fun _ => ⟨reg_ne R (by decide), reg_ne R (by decide)⟩) (last r j)
  refine ⟨C, fun n x v hv => ?_⟩
  obtain ⟨xs,hx,ht,hl⟩ := h v n hv.power hv.scratch (fun _ => hv.level.le)
  rw [expand_last, hv.level] at ht
  exact ⟨xs,hx,ht,by simpa only [pow_one] using hl⟩

private theorem prints_pair (q q' : Fin k × Fin d) :
    Prints (Inner R) 1 (pairCmd R q q')
      (fun _ x => [comm (bitRowAt x.1.2 q.1 q.2) (bitRowAt x.2 q'.1 q'.2)]) := by
  have hr : ∀ i, pairVars R i ≠ R .power ∧ pairVars R i ≠ R .scratch := by
    intro i
    cases i <;> simp [pairVars, R.injective.eq_iff]
  obtain ⟨C,h⟩ := exec_emitPatterns (pairVars R) (R .power) (R .scratch) (reg_ne R (by decide))
    hr (pair q.1 q.2 q'.1 q'.2)
  refine ⟨C, fun n x v hv => ?_⟩
  have hn : ∀ i, v (pairVars R i) ≤ n := by
    intro i
    cases i <;> simp [pairVars, hv.outer, hv.inner, hv.le, hv.le']
  obtain ⟨xs,hx,ht,hl⟩ := h v n hv.power hv.scratch hn
  rw [expand_pair] at ht
  simp only [pairVars, hv.outer, hv.inner] at ht
  exact ⟨xs,hx,ht,by simpa only [pow_one] using hl⟩

private theorem prints_single (q : Fin k × Fin d) :
    Prints (Outer R) 1 (singleCmd R q)
      (fun _ x => unaryRows x.2 (d*(k*x.2+q.1.val)+q.2.val) q.1 q.2) := by
  have hr : ∀ i, unaryVars R i ≠ R .power ∧ unaryVars R i ≠ R .scratch := by
    intro i
    cases i <;> simp [unaryVars, R.injective.eq_iff]
  obtain ⟨C,h⟩ := exec_emitPatterns (unaryVars R) (R .power) (R .scratch) (reg_ne R (by decide))
    hr (unary q.1 q.2)
  let a := d*k
  let b := d*q.1.val+q.2.val
  refine ⟨C*(a+b+1)+20*(a+b+1), fun n x v hv => ?_⟩
  let out := unaryRows x.2 (d*(k*x.2+q.1.val)+q.2.val) q.1 q.2
  have he := exec_withSlot (R .outer) (R .pin) (R .factor) (R .power) (R .scratch)
    (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) a b
    (emitPatterns (unaryVars R) (R .power) (R .scratch) (unary q.1 q.2))
    v hv.pin hv.factor hv.power hv.scratch (rowCodes out) (C*(a*n+b+n+2))
  let w := setReg (setReg v (R .factor) a) (R .pin) (a * v (R .outer) + b)
  have ho : w (R .outer) = x.2 := by simp [w, setReg, R.injective.eq_iff, hv.outer]
  have hp : w (R .pin) = a*x.2+b := by simp [w, hv.outer]
  have hn : ∀ i, w (unaryVars R i) ≤ a*n+b+n := by
    intro i
    have := Nat.mul_le_mul_left a hv.le
    have := hv.le
    cases i <;> simp only [unaryVars, ho, hp] <;> omega
  obtain ⟨xs,hx,ht,hl⟩ := h w (a*n+b+n)
    (by simp [w, setReg, R.injective.eq_iff, hv.power])
    (by simp [w, setReg, R.injective.eq_iff, hv.scratch]) hn
  have hpin : a*x.2+b = d*(k*x.2+q.1.val)+q.2.val := by dsimp only [a,b]; ring
  rw [expand_unary] at ht
  simp only [unaryVars, ho, hp, hpin] at ht
  obtain ⟨ys,hy,hu,hyl⟩ := he ⟨xs,hx,ht,hl⟩
  refine ⟨ys,hy,hu,hyl.trans ?_⟩
  rw [pow_one, Nat.add_mul, Nat.mul_assoc C, hv.outer]
  exact Nat.add_le_add (Nat.mul_le_mul_left C (by nlinarith [Nat.zero_le (b*n)]))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hv.le _))

private theorem prints_checks (d k : ℕ) :
    Prints (Start R) 3 (checksCmd R d k) (fun n _ => rows d k n) := by
  have hs := prints_outer R (prints_batch (block d k) (prints_single R))
  have hp := prints_outer R (prints_batch (block d k) (fun q =>
    prints_inner R (prints_batch (block d k) (prints_pair R q))))
  have hd := prints_batch (List.finRange d) (fun j =>
    prints_batch (List.finRange k) (prints_digit R j))
  exact ((hs.weaken (e' := 3) (by decide)).seq hp).seq (hd.weaken (by decide))

/-- The active tape consists exactly of the unary checks, ordered pair
commutators and final digit checks. All registers are restored, including
the input and any additional registers belonging to the caller. -/
theorem exec_program (d k : ℕ) :
    ∃ C : ℕ, ∀ v : Values κ, Ready R v →
      ∃ xs, Exec (program R d k) v xs v ∧
        xs.filter Op.active = rowCodes (rows d k (v (R .level))) ∧
        xs.length ≤ C * (v (R .level)+2)^3 := by
  obtain ⟨C,h⟩ := prints_checks R d k
  refine ⟨C+60, fun v hv => ?_⟩
  let n := v (R .level)
  have he := exec_withSlot (R .level) (R .count) (R .constant) (R .power) (R .scratch)
    (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide)) (reg_ne R (by decide))
    (reg_ne R (by decide)) (reg_ne R (by decide)) 1 1 (checksCmd R d k) v
    (hv .count (by decide)) (hv .constant (by decide))
    (hv .power (by decide)) (hv .scratch (by decide))
    (rowCodes (rows d k n)) (C * (n+2)^3)
  have hstart : Start R n ()
      (setReg (setReg v (R .constant) 1) (R .count) (1 * v (R .level) + 1)) := by
    constructor <;> simp [setReg, R.injective.eq_iff, n] <;> exact hv _ (by decide)
  obtain ⟨xs,hx,ht,hl⟩ := he (h n () _ hstart)
  refine ⟨xs,hx,ht,hl.trans ?_⟩
  rw [Nat.add_mul]
  have hpow : n+2 ≤ (n+2)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := n+2) (by omega) (by decide : 1 ≤ 3)
  exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 60 hpow)

end Networks.BitPrinter

#print axioms Networks.BitPrinter.exec_program
