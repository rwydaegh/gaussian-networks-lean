import Capacity.ChannelCode
import Capacity.Gaussian

/-! A finite rational mesh of factors for the word covariance matrices. -/

noncomputable section
namespace Capacity.LengthGrid
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Rational matrix entries can be computed uniformly even when the size varies. -/
def MatrixComputable {A : Type} [Primcodable A] {n : A → ℕ}
    (M : ∀ a, Mat (n a)) : Prop :=
  ∃ f : A × ℕ × ℕ → QCode, Computable f ∧
    ∀ a (i j : Fin (n a)), ((f (a,i.val,j.val)).val : ℝ) = M a i j

/-- Read a square factor from a row-major list. -/
def factor (n : ℕ) (u : List QCode) : Mat n :=
  Matrix.of fun i j => ((u[i.val * n + j.val]?.getD (0,0,0)).val : ℝ)

def gram {n : ℕ} (X : Mat n) : Mat n := X * Xᵀ

/-- Denominator minus one is used to agree with the rational encoding. -/
def OnMesh {n : ℕ} (d : ℕ) (X : Mat n) : Prop :=
  ∀ i j, ∃ p q : ℕ, p ≤ n * (d+1) ∧ q ≤ n * (d+1) ∧
    X i j = ((p : ℝ) - q) / ((d : ℝ) + 1)

def admissible (i : Input) (k : ℕ) (u : List QCode) : Prop :=
  (gram (factor (i.channel.d*k) u)).trace ≤ (i.channel.d : ℝ) * k / 2

def beats (i : Input) (k : ℕ) (q : QCode) (u v : List QCode) : Prop :=
  admissible i k u ∧ admissible i k v ∧
  (q.val : ℝ) < i.channel.detRatio k (gram (factor (i.channel.d*k) u))
    (gram (factor (i.channel.d*k) v))

end Capacity.LengthGrid
