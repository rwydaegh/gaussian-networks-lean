import Capacity.ComplexGames

/-! A four-position test for each tape. An equally large set of tests accepts
all answer pairs. It visits every question name, even names outside the
sampler support, and divides the loss probability by two. -/

noncomputable section
namespace Capacity.LIN

open Matrix

structure Schedule where
  n : ℕ
  pos : 0 < n
  row : Fin n → Fin n
  col : Fin n → Fin 4 → Fin (4 * n)
  pass : Fin n → Fin 4 → Fin 16 → Fin 16 → Bool

namespace Schedule

variable (S : Schedule)

abbrev Q := Fin (S.n + 4 * S.n)
abbrev T := Fin (S.n * 4 * 2)

def left (r : Fin S.n) : S.Q := finSumFinEquiv (.inl r)
def right (c : Fin (4 * S.n)) : S.Q := finSumFinEquiv (.inr c)

def index : (Fin S.n × Fin 4) × Bool ≃ S.T :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

def occurrence (u : (Fin S.n × Fin 4) × Bool) (b : Bool) : S.Q :=
  if b then
    S.right (if u.2 then finProdFinEquiv (u.1.2, u.1.1) else S.col u.1.1 u.1.2)
  else
    S.left (if u.2 then u.1.1 else S.row u.1.1)

def losses (u : (Fin S.n × Fin 4) × Bool) : Finset (Fin 16 × Fin 16) :=
  if u.2 then ∅ else Finset.univ.filter fun ab => S.pass u.1.1 u.1.2 ab.1 ab.2 = false

abbrev game : FiniteGame 16 where
  questions := S.n + 4 * S.n
  tests := S.n * 4 * 2
  tests_pos := Nat.mul_pos (Nat.mul_pos S.pos (by decide)) (by decide)
  question t := S.occurrence (S.index.symm t.1) t.2
  question_surjective := by
    intro x
    obtain ⟨r | j, rfl⟩ := (@finSumFinEquiv S.n (4 * S.n)).surjective x
    · exact ⟨(S.index ((r,0),true), false), by simp [occurrence, left]⟩
    · obtain ⟨⟨a,t⟩, rfl⟩ := (@finProdFinEquiv 4 S.n).surjective j
      exact ⟨(S.index ((t,a),true), true), by simp [occurrence, right]⟩
  losing t := S.losses (S.index.symm t)

/-- Only sampled questions contribute to loss. -/
theorem total {k : ℕ} (E : S.Q → Fin 16 → Matrix (Fin k) (Fin k) ℝ) :
    S.game.testTotal E =
      ∑ t : Fin S.n, ∑ i : Fin 4,
        ∑ ab ∈ Finset.univ.filter (fun ab : Fin 16 × Fin 16 => S.pass t i ab.1 ab.2 = false),
          (E (S.left (S.row t)) ab.1 * E (S.right (S.col t i)) ab.2).trace := by
  simp only [FiniteGame.testTotal, game]
  rw [← S.index.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [occurrence, losses]

theorem perfect {k : ℕ} (hk : 0 < k)
    (P : Fin S.n → Fin 16 → Matrix (Fin k) (Fin k) ℂ)
    (Q : Fin (4 * S.n) → Fin 16 → Matrix (Fin k) (Fin k) ℂ)
    (hp : ∀ r a, (P r a).IsHermitian ∧ P r a * P r a = P r a)
    (hq : ∀ j b, (Q j b).IsHermitian ∧ Q j b * Q j b = Q j b)
    (ht : ∀ r, ∑ a, P r a = 1) (hu : ∀ j, ∑ b, Q j b = 1)
    (hz : ∀ t i a b, S.pass t i a b = false → P (S.row t) a * Q (S.col t i) b = 0) :
    S.game.Perfect := by
  let E : S.Q → Fin 16 → Matrix (Fin k) (Fin k) ℂ := fun x =>
    Sum.elim P Q (finSumFinEquiv.symm x)
  apply FiniteGame.ComplexPerfect.toPerfect
  refine ⟨k, hk, E, ?_, ?_, ?_⟩
  · intro x a
    unfold E
    cases finSumFinEquiv.symm x with
    | inl r => exact hp r a
    | inr j => exact hq j a
  · intro x
    unfold E
    cases finSumFinEquiv.symm x with
    | inl r => exact ht r
    | inr j => exact hu j
  · simp only [FiniteGame.complexTestTotal, game]
    rw [← S.index.sum_comp]
    apply Finset.sum_eq_zero
    rintro ⟨⟨t,i⟩,u⟩ _
    cases u
    · simp only [losses, occurrence, E, left, right, Equiv.symm_apply_apply,
        Bool.false_eq_true, ite_false, ite_true, Sum.elim_inl, Sum.elim_inr]
      apply Finset.sum_eq_zero
      intro ab hab
      rw [hz t i ab.1 ab.2 (Finset.mem_filter.mp hab).2, Matrix.trace_zero]
    · simp [losses]

end Schedule
end Capacity.LIN

