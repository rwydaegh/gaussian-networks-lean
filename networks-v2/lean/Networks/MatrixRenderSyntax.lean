import Networks.MatrixPrinted

/-! Executable signed row spellings for the printed tests. -/

namespace Networks.MatrixRender

open MatrixPrinted MatrixSeed

abbrev Row (ι : Type*) := List (Bool × List ι)

/-- A word uses rightmost-factor-first order. -/
def mono {ι : Type*} (w : List ι) : Row ι := [(false, w)]

def oneRow {ι : Type*} : Row ι := mono []

def atom {ι : Type*} (x : ι) : Row ι := mono [x]

def neg {ι : Type*} (p : Row ι) : Row ι := p.map fun (b, w) => (!b, w)

def sub {ι : Type*} (p q : Row ι) : Row ι := p ++ neg q

def mul {ι : Type*} (p q : Row ι) : Row ι :=
  p.flatMap fun (b, w) => q.map fun (c, v) => (xor b c, v ++ w)

def twice {ι : Type*} (p : Row ι) : Row ι := p ++ p

def adj {d k : ℕ} : Symbol d k → Symbol d k
  | .U => .Ua
  | .Ua => .U
  | .J => .Ja
  | .Ja => .J
  | t => t

def transpose {d k : ℕ} (p : Row (Symbol d k)) : Row (Symbol d k) :=
  p.map fun (b, w) => (b, w.reverse.map adj)

def comm {ι : Type*} (p q : Row ι) : Row ι := sub (mul p q) (mul q p)

/-- The two positive copies encode the integer coefficient 2. -/
def signRow {d k : ℕ} (x : Symbol d k) : Row (Symbol d k) := sub (twice (atom x)) oneRow

/-- Twice a bit, with four sign factors after taking the square. -/
def bitRowAt {d k : ℕ} (ell : ℕ) (r : Fin k) (j : Fin d) : Row (Symbol d k) :=
  let p := mul (mul (mul (signRow (.C j r)) (mono (List.replicate ell .U)))
    (signRow (.B j r))) (mono (List.replicate ell .Ua))
  sub oneRow (mul p p)

def bitRow {d k n : ℕ} (i : Fin (d * (k * n))) : Row (Symbol d k) :=
  let (ell, r, j) := (MatrixWord.indexEquiv d k n).symm i
  bitRowAt ell.val r j

def slotWord {d k : ℕ} (i : ℕ) : List (Symbol d k) :=
  List.replicate i .J ++ [.D] ++ List.replicate i .Ja

def coverWord {d k : ℕ} (i : ℕ) : List (Symbol d k) :=
  List.replicate i .Ja ++ [.E] ++ List.replicate i .J

/-- Replace each seed variable by one word. Thus expansion preserves term count. -/
def seedRow {d k L : ℕ} (p : Row (Fin L)) : Row (Symbol d k) :=
  p.map fun (b, w) => (b, .E :: w.flatMap fun i => slotWord i.val)

/-- An index for every test of a level, plus the two inverse rows. -/
inductive Check (d k m L t : ℕ) where
  | inverseU | inverseJ | cover
  | symmetry (i : Fin m) | idempotence (i : Fin m)
  | commute (i j : Fin m)
  | commuteE (i : Fin m) | commuteD (i : Fin m) | commuteJ (i : Fin m)
  | decodeE (i : Fin L) | seed (r : Fin t) | pin (i : Fin m)
  | digit (j : Fin d) (r : Fin k)

/-- Test indices in the order emitted by the printer. -/
def checks (d k m L t : ℕ) : List (Check d k m L t) :=
  [.inverseU, .inverseJ, .cover] ++
  (List.ofFn fun i : Fin m =>
    [.symmetry i, .idempotence i, .commuteE i, .commuteD i, .commuteJ i, .pin i]).flatten ++
  (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => .commute i j).flatten ++
  (List.ofFn fun i : Fin L => .decodeE i) ++ (List.ofFn fun r : Fin t => .seed r) ++
  (List.ofFn fun j : Fin d => List.ofFn fun r : Fin k => .digit j r).flatten

/-- Spell each equation using integer coefficients and positive powers. -/
def spell {d k n : ℕ} (s : ListOfRows (d * (k * (n + 1)))) :
    Check d k (d * (k * (n + 1))) s.L s.rows.length → Row (Symbol d k)
  | .inverseU => sub (mono [.Ua, .U]) oneRow
  | .inverseJ => sub (mono [.Ja, .J]) oneRow
  | .cover => sub oneRow (List.ofFn fun i : Fin s.L => (false, coverWord i.val))
  | .symmetry i => sub (bitRow i) (transpose (bitRow i))
  | .idempotence i => sub (twice (bitRow i)) (mul (bitRow i) (bitRow i))
  | .commute i j => comm (bitRow i) (bitRow j)
  | .commuteE i => comm (bitRow i) (atom .E)
  | .commuteD i => comm (bitRow i) (atom .D)
  | .commuteJ i => comm (bitRow i) (atom .J)
  | .decodeE i => comm (atom .E) (mono (slotWord i.val))
  | .seed r => seedRow s.rows[r]
  | .pin i => mul (sub (twice (mono (slotWord i.val))) (bitRow i)) (atom .E)
  | .digit j r => sub (twice (atom (.T j r))) (bitRow (MatrixWord.index (Fin.last n) r j))

/-- The finite list of all signed integer polynomial rows at this level. -/
def rows {d k n : ℕ} (s : ListOfRows (d * (k * (n + 1)))) : List (Row (Symbol d k)) :=
  (checks d k (d * (k * (n + 1))) s.L s.rows.length).map (spell s)

end Networks.MatrixRender
