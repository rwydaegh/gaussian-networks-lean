import Networks.MatrixCompileRange
import Networks.MatrixRenderSyntax

/-! The three blocks of bit checks in the order used by the matrix printer. -/

namespace Networks.BitPrinter

open MatrixPrinted MatrixRender

variable {d k : ℕ}

def unaryRows (ell pin : ℕ) (r : Fin k) (j : Fin d) : List (Row (Symbol d k)) :=
  let b := bitRowAt ell r j
  [sub b (transpose b), sub (twice b) (mul b b), comm b (atom .E), comm b (atom .D),
    comm b (atom .J), mul (sub (twice (mono (slotWord pin))) b) (atom .E)]

def block (d k : ℕ) := (List.finRange k).flatMap fun r =>
  (List.finRange d).map fun j => (r,j)

def singles (d k n : ℕ) : List (Row (Symbol d k)) :=
  (List.range (n+1)).flatMap fun ell =>
    (block d k).flatMap fun q => unaryRows ell (d*(k*ell+q.1.val)+q.2.val) q.1 q.2

def pairs (d k n : ℕ) : List (Row (Symbol d k)) :=
  (List.range (n+1)).flatMap fun ell =>
    (block d k).flatMap fun q =>
      (List.range (n+1)).flatMap fun ell' =>
        (block d k).flatMap fun q' =>
          [comm (bitRowAt ell q.1 q.2) (bitRowAt ell' q'.1 q'.2)]

def digits (d k n : ℕ) : List (Row (Symbol d k)) :=
  (List.finRange d).flatMap fun j =>
    (List.finRange k).flatMap fun r =>
      [sub (twice (atom (.T j r))) (bitRowAt n r j)]

def rows (d k n : ℕ) : List (Row (Symbol d k)) :=
  singles d k n ++ pairs d k n ++ digits d k n

end Networks.BitPrinter
