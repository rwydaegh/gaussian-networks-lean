import Networks.MatrixReadBits
import Networks.MatrixWord
import Networks.MatrixSeed
import Networks.MatrixRankSyntax

/-! Equations printed on one level, after clearing rational denominators. -/
noncomputable section
namespace Networks.MatrixPrinted
open Networks.MatrixClock Networks.MatrixSeed Networks.MatrixPrintWords
open scoped Matrix Matrix.Norms.Frobenius
variable {N d k m n : ℕ}

def decoded (D J : Mat N) (i : ℕ) : Mat N := Jᵀ ^ i * D * J ^ i

structure Tests (s : ListOfRows m) (X : Fin m → Mat N) (E D J : Mat N) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  claim : Capacity.Edge.IsProjection E
  data : Capacity.Edge.IsProjection D
  shift : Jᵀ * J = 1
  contract : ∀ i, Contraction (X i)
  symm : ∀ i, ‖X i - (X i)ᵀ‖ ≤ a
  idem : ∀ i, ‖X i - X i * X i‖ ≤ a
  comm : ∀ i j, ‖X i * X j - X j * X i‖ ≤ a
  commE : ∀ i, ‖X i * E - E * X i‖ ≤ a
  commD : ∀ i, ‖X i * D - D * X i‖ ≤ a
  commJ : ∀ i, ‖X i * J - J * X i‖ ≤ a
  cover : ‖1 - ∑ i : Fin s.L, J ^ i.val * E * Jᵀ ^ i.val‖ ≤ a
  decodeE : ∀ i : Fin s.L, ‖E * decoded D J i.val - decoded D J i.val * E‖ ≤ a
  rows : ∀ r : Fin s.rows.length, ‖eval (fun i => decoded D J i.val) s.rows[r] * E‖ ≤ a
  pins : ∀ i : Fin m, ‖(decoded D J i.val - X i) * E‖ ≤ a

/-- The projections B and C represent signs by 2P−I. Transposes have
their own letters, checked by ordinary signed rows. -/
inductive Symbol (d k : ℕ) where
  | B (j : Fin d) (r : Fin k)
  | C (j : Fin d) (r : Fin k)
  | T (j : Fin d) (r : Fin k)
  | U | Ua | D | E | J | Ja
  deriving Fintype, DecidableEq

namespace Symbol

def pins (d k : ℕ) : MatrixRank.Pins d k (Symbol d k) where
  B := .B
  C := .C
  T := .T
  U := .U

def types : Symbol d k → MatrixGlobal.LetterKind
  | .U | .Ua | .J | .Ja => .unitary
  | _ => .projection

theorem valid (d k : ℕ) : (pins d k).Valid types :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

end Symbol

def sign (P : Mat N) : Mat N := (2 : ℝ) • P - 1

def bits (n : ℕ) (A : Symbol d k → Mat N) (i : Fin (d * (k * n))) : Mat N :=
  let (l,r,j) := (MatrixWord.indexEquiv d k n).symm i
  MatrixReadBits.bit 1 (sign (A (.B j r))) (sign (A (.C j r))) (A .U) l.val

@[simp] theorem bits_index (A : Symbol d k → Mat N) (l : Fin n) (r : Fin k) (j : Fin d) :
    bits n A (MatrixWord.index l r j) =
    MatrixReadBits.bit 1 (sign (A (.B j r))) (sign (A (.C j r))) (A .U) l.val := by
  simp [bits, MatrixWord.index]

structure LevelTests (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (a : ℝ) : Prop where
  tests : Tests s (bits (n+1) A) (A .E) (A .D) (A .J) a
  digit : ∀ j r, ‖A (.T j r) - bits (n+1) A (MatrixWord.index (Fin.last n) r j)‖ ≤ a
  digit_proj : ∀ j r, Capacity.Edge.IsProjection (A (.T j r))

end Networks.MatrixPrinted
