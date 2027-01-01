import Networks.SeedTableauCandidates
import Networks.SeedRows

/-! A fixed finite program and four integer size constants describe all
the seed lists for one language. The length determines the entire list.
Input bits occur only in the separate pin conditions. -/

noncomputable section
namespace Networks.Seed

open Turing Turing.MultiTapeTM SeedSelector SeedTableau SeedRows

structure Plan where
  k : ℕ
  State : Type
  fintype : Fintype State
  decEq : DecidableEq State
  tm : MultiTapeTM k Bool State
  c : ℕ
  d : ℕ
  B : ℕ
  D : ℕ
  B_pos : 0 < B
  enough : ∀ m, (candidates (bound B D m)).length ≤ timeBound c d m

attribute [instance] Plan.fintype Plan.decEq

namespace Plan
variable (S : Plan)

def time (m : ℕ) := timeBound S.c S.d m

def vars (m : ℕ) := bound S.B S.D m

def program (m : ℕ) : SeedCircuit.Circuit m :=
  circuit S.tm.outputToTape m (S.time m)

def rows (m : ℕ) : List (Candidate (S.program m).n (S.vars m)) :=
  candidateRows S.tm m (S.time m) (S.vars m) (S.enough m)

def tests (m : ℕ) : MatrixSeed.ListOfRows m := compile (S.program m) (S.vars m) (S.rows m)

def price (A : ℝ) (m : ℕ) : ℝ := A * (5 * (((S.program m).n : ℝ) + 1)^2)

theorem rows_length (m : ℕ) : (S.rows m).length = 2 * S.vars m ^ 3 :=
  length_candidateRows S.tm _ _ _ _

theorem size_le (m : ℕ) : (S.tests m).size ≤
    m + (S.program m).n + S.vars m + 1 +
      73 * ((S.program m).n ^ 2 + 4 * (S.program m).n + 4 * (2 * S.vars m ^ 3)) := by
  rw [← S.rows_length]
  exact SeedRows.size_le _ _ _

end Plan
end Networks.Seed
