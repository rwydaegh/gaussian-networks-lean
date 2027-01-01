import Networks.SeedSignsBase
import Capacity.ComplexGames
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-! Matrix identities for transferring a signed test between real and complex spaces. -/

namespace Networks.SeedSigns

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

noncomputable section

variable {N : ℕ}

theorem reflection_transpose {P : Mat N} (hP : Capacity.Edge.IsProjection P) :
    (reflection P)ᵀ = reflection P := by
  rw [reflection, transpose_sub, transpose_one, transpose_smul, hP.1]

theorem reflection_mul_self {P : Mat N} (hP : Capacity.Edge.IsProjection P) :
    reflection P * reflection P = 1 := by
  simp only [reflection, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    mul_one, one_mul, hP.2]
  module

/-- The projection onto the negative eigenspace of a symmetric involution. -/
def projection (A : Mat N) : Mat N := (1 / 2 : ℝ) • (1 - A)

theorem projection_isProjection {A : Mat N} (hA : Aᵀ = A) (hAA : A * A = 1) :
    Capacity.Edge.IsProjection (projection A) := by
  constructor
  · rw [projection, transpose_smul, transpose_sub, transpose_one, hA]
  · simp only [projection, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_sub, one_mul, mul_one, hAA]
    module

@[simp] theorem reflection_projection (A : Mat N) : reflection (projection A) = A := by
  simp only [reflection, projection, smul_smul]
  module

/-- Realification supplies a symmetric real involution for each Hermitian complex one. -/
theorem realify_projection (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = A) (hAA : A * A = 1) :
    Capacity.Edge.IsProjection (projection (Capacity.ComplexGames.realify N A)) := by
  apply projection_isProjection
  · rw [← Capacity.ComplexGames.realify_conjTranspose, hA]
  · rw [← map_mul, hAA, map_one]

/-- Realifying a complex solution of one row preserves its four zero residuals. -/
theorem defects_realify_zero (A : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (i j k : ℕ) (b : Bool) (hkk : A k * A k = 1)
    (hp : A i * A j * A k = if b then -1 else 1)
    (hij : A i * A j = A j * A i) (hik : A i * A k = A k * A i)
    (hjk : A j * A k = A k * A j) (t : Fin 4) :
    defects (fun v => projection (Capacity.ComplexGames.realify N (A v))) (i, j, k, b) t = 0 := by
  let f := Capacity.ComplexGames.realify N
  have hp' : A i * A j = if b then -A k else A k := by
    have h := congrArg (· * A k) hp
    rw [mul_assoc (A i * A j), hkk, mul_one] at h
    cases b <;> simpa using h
  fin_cases t
  · change reflection (projection (f (A i))) * reflection (projection (f (A j))) -
      (if b then -reflection (projection (f (A k))) else reflection (projection (f (A k)))) = 0
    rw [reflection_projection, reflection_projection, reflection_projection, ← map_mul, hp']
    cases b <;> simp
  · change reflection (projection (f (A i))) * reflection (projection (f (A j))) -
      reflection (projection (f (A j))) * reflection (projection (f (A i))) = 0
    simp only [reflection_projection, ← map_mul, hij, sub_self]
  · change reflection (projection (f (A i))) * reflection (projection (f (A k))) -
      reflection (projection (f (A k))) * reflection (projection (f (A i))) = 0
    simp only [reflection_projection, ← map_mul, hik, sub_self]
  · change reflection (projection (f (A j))) * reflection (projection (f (A k))) -
      reflection (projection (f (A k))) * reflection (projection (f (A j))) = 0
    simp only [reflection_projection, ← map_mul, hjk, sub_self]

abbrev complexify (N : ℕ) : Mat N →+* Matrix (Fin N) (Fin N) ℂ := Complex.ofRealHom.mapMatrix

theorem complexify_transpose (A : Mat N) : complexify N Aᵀ = (complexify N A)ᴴ := by
  ext i j
  change Complex.ofReal (A j i) = star (Complex.ofReal (A j i))
  simp

/-- Complexification preserves the unnormalized squared Frobenius norm. -/
theorem complexify_norm_sq (A : Mat N) : ‖complexify N A‖ ^ 2 = ‖A‖ ^ 2 := by
  rw [show ‖complexify N A‖ = ‖A‖ from
    Matrix.frobenius_norm_map_eq A Complex.ofReal Complex.norm_real]

/-- A real projection gives a complex unitary reflection in the same dimension. -/
def complexReflection (P : Mat N) (hP : Capacity.Edge.IsProjection P) :
    unitary (Matrix (Fin N) (Fin N) ℂ) :=
  ⟨complexify N (reflection P), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      ← complexify_transpose, reflection_transpose hP, ← map_mul, reflection_mul_self hP,
      map_one]⟩

theorem complexReflection_involutive (P : Mat N) (hP : Capacity.Edge.IsProjection P) :
    complexReflection P hP * complexReflection P hP = 1 := by
  apply Subtype.ext
  change complexify N (reflection P) * complexify N (reflection P) = 1
  rw [← map_mul, reflection_mul_self hP, map_one]

/-- A mean bound on the four normalized squared residuals gives a bound for one
residual at an actual row occurrence. -/
theorem exists_defect_of_mean {m : ℕ} [Nonempty (Fin m)] (hn : 0 < N)
    (rows : Fin m → Triple) (P : ℕ → Mat N) (gap : ℝ)
    (hmean : gap ≤ (∑ i, (∑ t, ‖defects P (rows i) t‖ ^ 2) / N) / m) :
    ∃ i t, gap * (N : ℝ) / 4 ≤ ‖defects P (rows i) t‖ ^ 2 := by
  have hm' : 0 < m := by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin m)
  have hm : (0 : ℝ) < m := by exact_mod_cast hm'
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hrows : (∑ _i : Fin m, gap) ≤ ∑ i, (∑ t, ‖defects P (rows i) t‖ ^ 2) / N := by
    simpa [mul_comm] using (le_div_iff₀ hm).mp hmean
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hrows
  have htests : (∑ _t : Fin 4, gap * (N : ℝ) / 4) ≤ ∑ t, ‖defects P (rows i) t‖ ^ 2 := by
    have h : (4 : ℝ) * (gap * (N : ℝ) / 4) = gap * (N : ℝ) := by ring
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, h] using (le_div_iff₀ hN).mp hi
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htests
  exact ⟨i, t, ht⟩

end

end Networks.SeedSigns
