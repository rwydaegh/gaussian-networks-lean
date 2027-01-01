import Networks.MatrixCompressWords
import Networks.MatrixCompressLetters

/-! Finite matrix programs in the actual coordinate space of a projection. -/

noncomputable section

namespace Networks.MatrixCompress

open Matrix MatrixClock
open scoped Matrix Matrix.Norms.Frobenius
variable {N : ℕ} {P : Mat N} {V J : Type}

theorem extend_eval (c : GraphCorner.Coordinates P) (B : V → Mat c.dim) (e : Dove.Expr V) :
    c.extend (e.eval B) = evalWithUnit P (fun i => c.extend (B i)) e := by
  induction e with
  | var i => rfl
  | const q =>
      change c.extend ((q : ℝ) • 1) = (q : ℝ) • P
      calc
        _ = (q : ℝ) • c.extend 1 := by
          simp only [GraphCorner.Coordinates.extend, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by rw [c.extend_one]
  | add p q hp hq => simp only [Dove.Expr.eval, evalWithUnit, c.extend_add, hp, hq]
  | mul p q hp hq => simp only [Dove.Expr.eval, evalWithUnit, c.extend_mul, hp, hq]
  | adj e he => simp only [Dove.Expr.eval, evalWithUnit, c.extend_transpose, he]

/-- Row stability in the actual smaller matrix algebra, in the same
unnormalized Frobenius convention as the ambient row. -/
theorem coordinate_residual_le (c : GraphCorner.Coordinates P)
    (A : V → Mat N) (B : V → Mat c.dim) (ε : ℝ)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - c.extend (B i)‖ ≤ ε)
    (e : Dove.Expr V) :
    ‖e.eval B‖ ≤ ‖e.eval A‖ + size e * ε := by
  rw [← Dove.frobenius_norm_extend c (e.eval B), extend_eval]
  exact residual_le P A (fun i => c.extend (B i)) ε (range_projection c) hA
    (fun i => contraction_extend c _ (hB i)) (fun i => c.support_left (B i))
    (fun i => c.support_right (B i)) herr e

/-- Two-sided substitution bounds needed when a coordinate word is
transported across a branch into another level. -/
theorem coordinate_one_sided_error_le (c : GraphCorner.Coordinates P)
    (A : V → Mat N) (B : V → Mat c.dim) (ε : ℝ)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - c.extend (B i)‖ ≤ ε)
    (e : Dove.Expr V) :
    ‖P * e.eval A - c.extend (e.eval B)‖ ≤ size e * ε ∧
      ‖e.eval A * P - c.extend (e.eval B)‖ ≤ size e * ε := by
  rw [extend_eval]
  exact one_sided_eval_error_le P A (fun i => c.extend (B i)) ε (range_projection c) hA
    (fun i => contraction_extend c _ (hB i)) (fun i => c.support_left (B i))
    (fun i => c.support_right (B i)) herr e

theorem kind_contraction {k : Dove.Kind} {X : Mat N} (h : k.Valid X) : Contraction X := by
  cases k with
  | proj => exact contraction_projection h
  | contr => exact (contraction_iff _).mpr h
  | symm => exact (contraction_iff _).mpr h.2

/-- One simultaneous choice restores the three Dove letter types. Symmetric
and unrestricted contractions require only compression. -/
theorem exists_valid_coordinate_letters (c : GraphCorner.Coordinates P)
    (kind : V → Dove.Kind) (A : V → Mat N) (hA : ∀ i, (kind i).Valid (A i)) :
    ∃ B : V → Mat c.dim, (∀ i, (kind i).Valid (B i)) ∧
      ∀ i, ‖P * A i * P - c.extend (B i)‖ ≤ ‖P * A i - A i * P‖ := by
  classical
  have hb (i : V) :
      ∃ B : Mat c.dim, (kind i).Valid B ∧
        ‖P * A i * P - c.extend B‖ ≤ ‖P * A i - A i * P‖ := by
    have hi := hA i
    have hc := contraction_compress c (A i) (kind_contraction hi)
    cases hkind : kind i with
    | proj =>
        rw [hkind] at hi
        have hAi : Capacity.Edge.IsProjection (A i) := hi
        obtain ⟨B, hB, hdist, _⟩ := exists_rounded_projection c (A i) hAi
        exact ⟨B, hB, by simpa only [norm_sub_rev (P * A i * P) (c.extend B)] using hdist⟩
    | contr =>
        refine ⟨c.compress (A i), (contraction_iff _).mp hc, ?_⟩
        rw [c.extend_compress, sub_self, norm_zero]
        exact norm_nonneg _
    | symm =>
        rw [hkind] at hi
        have ht : (A i)ᵀ = A i := hi.1
        refine ⟨c.compress (A i), ⟨?_, (contraction_iff _).mp hc⟩, ?_⟩
        · rw [← compress_transpose, ht]
        · rw [c.extend_compress, sub_self, norm_zero]
          exact norm_nonneg _
  choose B hB hdist using hb
  exact ⟨B, hB, hdist⟩

/-- The sum-of-squares constant for a finite row system with raw row budget
`a * δ` and per-letter locality and replacement budget `b * δ`. -/
def systemConstant [Fintype J] (S : Dove.System V J) (a b : ℝ) : ℝ :=
  ∑ j, (a + size (S.residual j) * b) ^ 2

/-- Every residual is estimated in the original Frobenius units, so the
squared budget scales with `δ²` and the explicit size of the fixed system. -/
theorem coordinate_defect_le [Fintype J] (c : GraphCorner.Coordinates P)
    (S : Dove.System V J) (A : V → Mat N) (B : V → Mat c.dim)
    (a b δ : ℝ)
    (hA : ∀ i, Contraction (A i)) (hB : ∀ i, Contraction (B i))
    (herr : ∀ i, ‖P * A i - A i * P‖ + ‖P * A i * P - c.extend (B i)‖ ≤ b * δ)
    (hrows : ∀ j, ‖(S.residual j).eval A‖ ≤ a * δ) :
    S.defect B ≤ systemConstant S a b * δ ^ 2 := by
  have hrow (j : J) : ‖(S.residual j).eval B‖ ≤ (a + size (S.residual j) * b) * δ := by
    calc
      _ ≤ ‖(S.residual j).eval A‖ + size (S.residual j) * (b * δ) :=
        coordinate_residual_le c A B (b * δ) hA hB herr (S.residual j)
      _ ≤ a * δ + size (S.residual j) * (b * δ) := add_le_add (hrows j) le_rfl
      _ = _ := by ring
  rw [Dove.System.defect, systemConstant, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hrow j))).mpr (hrow j)

/-- Compress a valid family and restore each projection, with one certified
bound for all the rows in the smaller matrix algebra. -/
theorem exists_compressed_system [Fintype J] (c : GraphCorner.Coordinates P)
    (S : Dove.System V J) (A : V → Mat N) (hA : S.Valid A)
    (a b δ : ℝ) (hloc : ∀ i, ‖P * A i - A i * P‖ ≤ b * δ)
    (hrows : ∀ j, ‖(S.residual j).eval A‖ ≤ a * δ) :
    ∃ B : V → Mat c.dim, S.Valid B ∧
      (∀ i, ‖P * A i * P - c.extend (B i)‖ ≤ ‖P * A i - A i * P‖) ∧
      S.defect B ≤ systemConstant S a (2 * b) * δ ^ 2 := by
  obtain ⟨B, hB, herr⟩ := exists_valid_coordinate_letters c S.kind A hA
  refine ⟨B, hB, herr, coordinate_defect_le c S A B a (2 * b) δ
    (fun i => kind_contraction (hA i)) (fun i => kind_contraction (hB i)) ?_ hrows⟩
  intro i
  linarith [hloc i, herr i]

end Networks.MatrixCompress

#print axioms Networks.MatrixCompress.coordinate_residual_le
#print axioms Networks.MatrixCompress.exists_compressed_system
#print axioms Networks.MatrixCompress.exists_rounded_unitary
