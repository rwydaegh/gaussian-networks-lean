import Networks.BitPrinterFormats
import Networks.BitPrinterBase

/-! Fixed signed patterns for the six single-bit checks, the two-bit
commutator and the last-digit check. -/

namespace Networks.BitPrinter

open MatrixPrinted MatrixRender

variable {a : Type} {d k : ℕ}

private def bitPattern (i : a) (r : Fin k) (j : Fin d) : Pattern a d k :=
  let sign (x : Symbol d k) : Pattern a d k := sub (twice (atom (x, none))) oneRow
  let p := mul (mul (mul (sign (.C j r)) (atom (.U, some i)))
    (sign (.B j r))) (atom (.Ua, some i))
  sub oneRow (mul p p)

private def slotPattern (i : a) : Pattern a d k :=
  mono [(.J, some i), (.D, none), (.Ja, some i)]

private def transposePattern (p : Pattern a d k) : Pattern a d k :=
  p.map fun z => (z.1, z.2.reverse.map fun q => (adj q.1, q.2))

/-- The first exponent is the bit level. The second exponent is the
position of this bit in the packed word. -/
def unary (r : Fin k) (j : Fin d) : List (Pattern Bool d k) :=
  let b := bitPattern false r j
  [sub b (transposePattern b), sub (twice b) (mul b b),
    comm b (atom (.E, none)), comm b (atom (.D, none)), comm b (atom (.J, none)),
    mul (sub (twice (slotPattern true)) b) (atom (.E, none))]

/-- The two bits have independent level counters. -/
def pair (r : Fin k) (j : Fin d) (r' : Fin k) (j' : Fin d) : List (Pattern Bool d k) :=
  [comm (bitPattern false r j) (bitPattern true r' j')]

def last (r : Fin k) (j : Fin d) : List (Pattern Unit d k) :=
  [sub (twice (atom (.T j r, none))) (bitPattern () r j)]

private theorem expand_sub (f : a → ℕ) (p q : Pattern a d k) :
    expand f (sub p q) = sub (expand f p) (expand f q) := by
  simp [expand, sub, neg, Function.comp_def]

private theorem expand_twice (f : a → ℕ) (p : Pattern a d k) :
    expand f (twice p) = twice (expand f p) := by
  simp [expand, twice]

private theorem expand_mul (f : a → ℕ) (p q : Pattern a d k) :
    expand f (mul p q) = mul (expand f p) (expand f q) := by
  simp [expand, mul, List.flatMap_map, List.map_flatMap, Function.comp_def,
    List.flatMap_append]

private theorem expand_comm (f : a → ℕ) (p q : Pattern a d k) :
    expand f (comm p q) = comm (expand f p) (expand f q) := by
  simp only [MatrixRender.comm, expand_sub, expand_mul]

private theorem expand_transpose_word (f : a → ℕ) (w : List (Symbol d k × Option a)) :
    ((w.reverse.map fun q => (adj q.1, q.2)).flatMap fun q =>
      List.replicate (q.2.elim 1 f) q.1) =
      (w.flatMap fun q => List.replicate (q.2.elim 1 f) q.1).reverse.map adj := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [List.reverse_cons, List.map_append, List.flatMap_append, ih, List.flatMap_cons,
      List.reverse_append, List.map_append]
    simp

private theorem expand_transpose (f : a → ℕ) (p : Pattern a d k) :
    expand f (transposePattern p) = transpose (expand f p) := by
  simp only [expand, transposePattern, transpose, List.map_map, Function.comp_def, expand_transpose_word]

private theorem expand_atom (f : a → ℕ) (x : Symbol d k) :
    expand f (atom (x, none)) = atom x := rfl

private theorem expand_one (f : a → ℕ) :
    expand f (oneRow : Pattern a d k) = oneRow := rfl

private theorem expand_power (f : a → ℕ) (i : a) (x : Symbol d k) :
    expand f (atom (x, some i)) = mono (List.replicate (f i) x) := by
  simp [expand, atom, mono, Option.elim]

private theorem expand_bit (f : a → ℕ) (i : a) (r : Fin k) (j : Fin d) :
    expand f (bitPattern i r j) = bitRowAt (f i) r j := by
  simp only [bitPattern, bitRowAt, signRow, expand_sub, expand_twice, expand_mul,
    expand_power, expand_atom, expand_one]

private theorem expand_slot (f : a → ℕ) (i : a) :
    expand f (slotPattern (d := d) (k := k) i) = mono (slotWord (f i)) := by
  simp [expand, slotPattern, mono, slotWord, Option.elim, List.append_assoc]

theorem expand_unary (f : Bool → ℕ) (r : Fin k) (j : Fin d) :
    (unary r j).map (expand f) = unaryRows (f false) (f true) r j := by
  simp only [unary, unaryRows, List.map_cons, List.map_nil, expand_sub, expand_transpose,
    expand_twice, expand_mul, expand_comm, expand_atom, expand_bit, expand_slot]

theorem expand_pair (f : Bool → ℕ) (r : Fin k) (j : Fin d) (r' : Fin k) (j' : Fin d) :
    (pair r j r' j').map (expand f) =
      [comm (bitRowAt (f false) r j) (bitRowAt (f true) r' j')] := by
  simp only [pair, List.map_cons, List.map_nil, expand_comm, expand_bit]

theorem expand_last (f : Unit → ℕ) (r : Fin k) (j : Fin d) :
    (last r j).map (expand f) = [sub (twice (atom (.T j r))) (bitRowAt (f ()) r j)] := by
  simp only [last, List.map_cons, List.map_nil, expand_sub, expand_twice, expand_atom, expand_bit]

end Networks.BitPrinter

#print axioms Networks.BitPrinter.expand_unary
#print axioms Networks.BitPrinter.expand_pair
#print axioms Networks.BitPrinter.expand_last
