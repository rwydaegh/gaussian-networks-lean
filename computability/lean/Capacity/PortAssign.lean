import Capacity.Ports
import Mathlib.Data.Finset.Sort

/-! Assign a separate port to each occurrence of a question in the uniform test list. -/

namespace Capacity

open Matrix BigOperators
open scoped Matrix Matrix.Norms.Frobenius

/-- A uniform test list after discarding questions which occur in no test.
Repeated tests and repeated questions within one test are allowed. -/
structure FiniteGame (A : ℕ) where
  questions : ℕ
  tests : ℕ
  question : Fin tests × Bool → Fin questions
  question_surjective : Function.Surjective question
  tests_pos : 0 < tests
  losing : Fin tests → Finset (Fin A × Fin A)

/-- A finite family of consistency edges on enough vertices for the occurrences. -/
structure Expansion (d : ℕ) (κ : ℝ) (h : ℕ) where
  copies : ℕ
  lower : h ≤ copies
  upper : copies ≤ 21 * h
  step : Fin d → Equiv.Perm (Fin copies)
  gap : ∀ (k : ℕ) (f : Fin copies → Matrix (Fin k) (Fin k) ℝ),
    κ * (∑ u, ‖f u - Ports.mean f‖ ^ 2) ≤ ∑ g, ∑ u, ‖f u - f (step g u)‖ ^ 2

/-- Padded point copies with disjoint test ports and a uniform fibre gap. -/
structure PortData (A d : ℕ) (κ : ℝ) where
  questions : ℕ
  tests : ℕ
  tests_pos : 0 < tests
  copies : Fin questions → ℕ
  copies_pos : ∀ x, 0 < copies x
  game : Ports.Game (fun x => Fin (copies x)) (Fin A) (Fin tests)
  step : Fin d → ∀ x, Equiv.Perm (Fin (copies x))
  gap : ∀ k : ℕ, Ports.SpectralGap (Fin k) (fun g x u => step g x u) κ
  budget : (Fintype.card (Σ x, Fin (copies x)) : ℝ) * A ≤
    42 * (A : ℝ) * Fintype.card (Fin tests)

namespace PortData

variable {A d : ℕ} {κ : ℝ} (P : PortData A d κ)

abbrev X := Fin P.questions
abbrev T := Fin P.tests
abbrev U (x : P.X) := Fin (P.copies x)

abbrev move (g : Fin d) (x : P.X) (u : P.U x) : P.U x := P.step g x u

instance : Nonempty P.T := ⟨⟨0, P.tests_pos⟩⟩

instance (x : P.X) : Nonempty (P.U x) := ⟨⟨0, P.copies_pos x⟩⟩

/-- Perfect projective measurements on the questions, evaluated at their test ports. -/
def Perfect : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (E : P.X → Fin A → Matrix (Fin k) (Fin k) ℝ),
    (∀ x a, Edge.IsProjection (E x a)) ∧ (∀ x, (∑ a, E x a) = 1) ∧
    Ports.testTotal P.game (fun p a => E p.1 a) = 0

/-- The uniform lower bound on loss in every positive dimension. -/
def Sound (value : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → Ports.Soundness P.game (Fin k) value

end PortData

namespace FiniteGame

variable {A : ℕ} (F : FiniteGame A)

/-- Total trace of losing pairs before normalization by dimension and number of tests. -/
noncomputable def testTotal {k : ℕ} (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℝ) :
    ℝ :=
  ∑ t, ∑ ab ∈ F.losing t, (E (F.question (t, false)) ab.1 * E (F.question (t, true)) ab.2).trace

/-- There are projective measurements with zero total loss in some positive dimension. -/
def Perfect : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℝ),
    (∀ x a, Edge.IsProjection (E x a)) ∧ (∀ x, (∑ a, E x a) = 1) ∧ F.testTotal E = 0

/-- All POVMs in every positive dimension lose with probability at least value. -/
def Sound (value : ℝ) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℝ),
    (∀ x a, (E x a).PosSemidef) → (∀ x, (∑ a, E x a) = 1) →
    value ≤ F.testTotal E / ((Fintype.card (Fin k) : ℝ) * Fintype.card (Fin F.tests))

/-- Encode each position in the test list as an index, with the two players distinct. -/
def occurrenceIndex : Fin F.tests × Bool ≃ Fin (F.tests * 2) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

/-- All occurrence indices carrying the given question. -/
def occurrences (x : Fin F.questions) : Finset (Fin (F.tests * 2)) :=
  Finset.univ.filter fun i => F.question (F.occurrenceIndex.symm i) = x

abbrev height (x : Fin F.questions) : ℕ := (F.occurrences x).card

theorem height_pos (x : Fin F.questions) : 0 < F.height x := by
  obtain ⟨p, hp⟩ := F.question_surjective x
  exact Finset.card_pos.mpr ⟨F.occurrenceIndex p, by simp [occurrences, hp]⟩

theorem sum_height : ∑ x, F.height x = F.tests * 2 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin (F.tests * 2))))
    (t := (Finset.univ : Finset (Fin F.questions)))
    (f := F.question ∘ F.occurrenceIndex.symm)
    (fun _ _ => Finset.mem_univ _)
  simpa [height, occurrences] using h.symm

variable {d : ℕ} {κ : ℝ} (B : ∀ x : Fin F.questions, Expansion d κ (F.height x))

private def occurrenceAtQuestion (p : Fin F.tests × Bool) : Σ x, F.occurrences x :=
  ⟨F.question p, ⟨F.occurrenceIndex p, by simp [occurrences]⟩⟩

private def rankOccurrence (x : Fin F.questions) (i : F.occurrences x) : Fin (B x).copies :=
  Fin.castLE (B x).lower (((F.occurrences x).orderIsoOfFin rfl).symm i)

/-- Rank the occurrence among the indices in its fibre and include the rank among the points. -/
def assignedPort (p : Fin F.tests × Bool) : Σ x, Fin (B x).copies :=
  Sigma.map id (F.rankOccurrence B) (F.occurrenceAtQuestion p)

theorem assignedPort_injective : Function.Injective (F.assignedPort B) := by
  have hrank (x : Fin F.questions) : Function.Injective (F.rankOccurrence B x) :=
    (Fin.castLE_injective (B x).lower).comp ((F.occurrences x).orderIsoOfFin rfl).symm.injective
  intro p q hpq
  have hi := Function.Injective.sigma_map Function.injective_id hrank hpq
  exact F.occurrenceIndex.injective (congrArg (fun z : Σ x, F.occurrences x => z.2.val) hi)

/-- The total number of padded points is at least two per test. -/
theorem point_count_lower :
    2 * F.tests ≤ Fintype.card (Σ x, Fin (B x).copies) := by
  have h := Fintype.card_le_of_injective _ (F.assignedPort_injective B)
  simpa [Nat.mul_comm] using h

/-- The total number of padded points is at most forty-two per test. -/
theorem point_count_upper :
    Fintype.card (Σ x, Fin (B x).copies) ≤ 42 * F.tests := by
  calc
    _ = ∑ x, (B x).copies := by simp
    _ ≤ ∑ x, 21 * F.height x := Finset.sum_le_sum fun x _ => (B x).upper
    _ = 42 * F.tests := by rw [← Finset.mul_sum, F.sum_height]; omega

/-- Build the bounded-incidence game with one port per test position. -/
def toPortData : PortData A d κ where
  questions := F.questions
  tests := F.tests
  tests_pos := F.tests_pos
  copies x := (B x).copies
  copies_pos x := (F.height_pos x).trans_le (B x).lower
  game := ⟨F.assignedPort B, F.assignedPort_injective B, F.losing⟩
  step g x := (B x).step g
  gap k x f := (B x).gap k f
  budget := by
    have h := Nat.mul_le_mul_right A (F.point_count_upper B)
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (show (Fintype.card (Σ x, Fin (B x).copies) : ℝ) * A ≤ 42 * F.tests * A by
        exact_mod_cast h)

@[simp] theorem toPortData_testTotal {k : ℕ}
    (E : Fin F.questions → Fin A → Matrix (Fin k) (Fin k) ℝ) :
    Ports.testTotal (F.toPortData B).game (fun p a => E p.1 a) = F.testTotal E := rfl

@[simp] theorem toPortData_perfect : (F.toPortData B).Perfect ↔ F.Perfect := Iff.rfl

@[simp] theorem toPortData_sound (value : ℝ) :
    (F.toPortData B).Sound value ↔ F.Sound value := Iff.rfl

end FiniteGame

end Capacity
