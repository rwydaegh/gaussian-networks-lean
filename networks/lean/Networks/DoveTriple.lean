import Networks.DoveCorners
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Networks.Dove.Words

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℚ R]
variable {α : Type*} {e f g : R}

/-- The reference word identifies the first corner with three orthogonal copies. -/
theorem exists_three_copies (words : Words α e f g) :
    ∃ Z : Fin 3 → R, (∀ i, Z i * e = Z i) ∧
      ∀ i j, star (Z i) * Z j = if i = j then e else 0 := by
  let Z : Fin 3 → R := ![e, words.J₂, words.J₃]
  let E : Fin 3 → R := ![e, f, g]
  let p := words.p12 words.identity
  let q := words.p13 words.identity
  let r := words.p23 words.identity
  have hself (i : Fin 3) : star (E i) = E i := by
    fin_cases i
    · exact p.pe.selfAdjoint
    · exact p.pf.selfAdjoint
    · exact q.pf.selfAdjoint
  have hleft (i : Fin 3) : E i * Z i = Z i := by
    fin_cases i
    · exact p.pe.idempotent
    · exact p.left_star_X
    · exact q.left_star_X
  have hright (i : Fin 3) : Z i * e = Z i := by
    fin_cases i
    · exact p.pe.idempotent
    · exact p.right_star_X
    · exact q.right_star_X
  have hdiag (i : Fin 3) : star (Z i) * Z i = e := by
    fin_cases i
    · change star e * e = e
      rw [p.pe.selfAdjoint, p.pe.idempotent]
    · exact words.star_J₂_mul
    · exact words.star_J₃_mul
  have horth (i j : Fin 3) (hne : i ≠ j) : E i * E j = 0 := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hne rfl).elim
      | exact p.orthogonal
      | exact p.orthogonal_rev
      | exact q.orthogonal
      | exact q.orthogonal_rev
      | exact r.orthogonal
      | exact r.orthogonal_rev
  refine ⟨Z, hright, ?_⟩
  intro i j
  split_ifs with h
  · subst j
    exact hdiag i
  have hs : star (Z i) * E i = star (Z i) := by
    simpa only [star_mul, hself i] using congrArg star (hleft i)
  calc
    star (Z i) * Z j = (star (Z i) * E i) * (E j * Z j) := by rw [hs, hleft j]
    _ = star (Z i) * (E i * E j) * Z j := by simp only [mul_assoc]
    _ = 0 := by rw [horth i j h, mul_zero, zero_mul]

end Networks.Dove.Words
