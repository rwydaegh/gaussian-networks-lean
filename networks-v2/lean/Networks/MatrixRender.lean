import Networks.MatrixRenderSemantics
import Networks.MatrixRenderSize
import Networks.MatrixGlobalLocal

/-! Read back the printed level tests from signed integer rows. -/

noncomputable section

namespace Networks.MatrixRender

open Matrix MatrixClock MatrixPrinted MatrixPrintWords MatrixSeed
open scoped Matrix Matrix.Norms.Frobenius

variable {d k n N : ℕ}

abbrev Typed (A : Symbol d k → Mat N) : Prop :=
  ∀ l, (MatrixGlobal.LetterKind.localKind (Symbol.types l)).Valid (A l)

theorem mem_checks {d k m L t : ℕ} (c : Check d k m L t) : c ∈ checks d k m L t := by
  cases c <;> simp [checks]

theorem spell_mem_rows (s : ListOfRows (d * (k * (n + 1))))
    (c : Check d k (d * (k * (n + 1))) s.L s.rows.length) : spell s c ∈ rows s :=
  List.mem_map.mpr ⟨c, mem_checks c, rfl⟩

private def exactAdjoints (A : Symbol d k → Mat N) : Symbol d k → Mat N
  | .Ua => (A .U)ᵀ
  | .Ja => (A .J)ᵀ
  | l => A l

private theorem exactAdjoints_transpose (A : Symbol d k → Mat N) (hA : Typed A) (l : Symbol d k) :
    exactAdjoints A (adj l) = (exactAdjoints A l)ᵀ := by
  cases l with
  | B j r => exact ((hA (.B j r) : Capacity.Edge.IsProjection _).1).symm
  | C j r => exact ((hA (.C j r) : Capacity.Edge.IsProjection _).1).symm
  | T j r => exact ((hA (.T j r) : Capacity.Edge.IsProjection _).1).symm
  | D => exact ((hA .D : Capacity.Edge.IsProjection _).1).symm
  | E => exact ((hA .E : Capacity.Edge.IsProjection _).1).symm
  | U | J => rfl
  | Ua | Ja => simp [exactAdjoints, adj]

private theorem exactAdjoints_contraction (A : Symbol d k → Mat N) (hA : Typed A) (l : Symbol d k) :
    Contraction (exactAdjoints A l) := by
  cases l with
  | Ua => exact (MatrixGlobal.LocalKind.Valid.contraction (hA .U)).transpose
  | Ja => exact (MatrixGlobal.LocalKind.Valid.contraction (hA .J)).transpose
  | _ => exact MatrixGlobal.LocalKind.Valid.contraction (hA _)

private theorem norm_inverse_residual {U V : Mat N} (hU : Contraction U) (hu : Uᵀ * U = 1) :
    ‖V - Uᵀ‖ ≤ ‖U * V - 1‖ := by
  have he : Uᵀ * (U * V - 1) = V - Uᵀ := by rw [mul_sub, ← mul_assoc, hu, one_mul, mul_one]
  rw [← he]
  exact mul_left_le hU.transpose _

private theorem change_le (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (hA : Typed A) {e : ℝ} (he : 0 ≤ e)
    (hrows : ∀ p ∈ rows s, ‖eval A p‖ ≤ e) (l : Symbol d k) : ‖A l - exactAdjoints A l‖ ≤ e := by
  cases l with
  | Ua =>
    have h := hrows _ (spell_mem_rows s .inverseU)
    exact (norm_inverse_residual (MatrixGlobal.LocalKind.Valid.contraction (hA .U)) (hA .U)).trans
      (by simpa [spell, word] using h)
  | Ja =>
    have h := hrows _ (spell_mem_rows s .inverseJ)
    exact (norm_inverse_residual (MatrixGlobal.LocalKind.Valid.contraction (hA .J)) (hA .J)).trans
      (by simpa [spell, word] using h)
  | _ => simpa [exactAdjoints] using he

private theorem residual_exactAdjoints (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (c : Check d k (d * (k * (n + 1))) s.L s.rows.length) :
    residual s (exactAdjoints A) c = residual s A c := by
  have hb (i : Fin (d * (k * (n + 1)))) : bits (n+1) (exactAdjoints A) i = bits (n+1) A i := by
    obtain ⟨ell, r, j, rfl⟩ := MatrixWord.index_surjective i
    rw [bits_index, bits_index]
    rfl
  cases c <;> simp only [residual, hb, exactAdjoints]

private theorem sign_contraction {P : Mat N} (hP : Capacity.Edge.IsProjection P) : Contraction (sign P) := by
  have hs : (sign P)ᵀ = sign P := by simp [sign, hP.1]
  have he : sign P * sign P = 1 := by
    simp only [sign, two_smul, mul_sub, sub_mul, add_mul, mul_add, hP.2, one_mul, mul_one]
    abel
  apply (MatrixGlobal.contraction_iff_psd _).2
  rw [hs, he, sub_self]
  exact PosSemidef.zero

private theorem bit_contraction (A : Symbol d k → Mat N) (hA : Typed A)
    (i : Fin (d * (k * (n + 1)))) : Contraction (bits (n+1) A i) := by
  obtain ⟨ell, r, j, rfl⟩ := MatrixWord.index_surjective i
  rw [bits_index]
  exact MatrixReadBits.bit_contraction contraction_one (sign_contraction (hA (.B j r)))
    (sign_contraction (hA (.C j r))) (MatrixGlobal.LocalKind.Valid.contraction (hA .U)) _

private theorem tests_of_residual (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (hA : Typed A) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ c, ‖residual s A c‖ ≤ a) : MatrixPrinted.LevelTests s A a where
  tests := {
    nonneg := ha
    claim := hA .E
    data := hA .D
    shift := hA .J
    contract := bit_contraction A hA
    symm := fun i => h (.symmetry i)
    idem := fun i => h (.idempotence i)
    comm := fun i j => h (.commute i j)
    commE := fun i => h (.commuteE i)
    commD := fun i => h (.commuteD i)
    commJ := fun i => h (.commuteJ i)
    cover := h .cover
    decodeE := fun i => h (.decodeE i)
    rows := fun r => h (.seed r)
    pins := fun i => h (.pin i) }
  digit := fun j r => h (.digit j r)
  digit_proj := fun j r => hA (.T j r)

/-- Read the numerical tests using any common upper bound on row letter counts. -/
theorem sound_of_letters (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (hA : Typed A) {e b : ℝ} (he : 0 ≤ e) (hb : 0 ≤ b)
    (hrows : ∀ p ∈ rows s, ‖eval A p‖ ≤ e) (hletters : ∀ p ∈ rows s, (letters p : ℝ) ≤ b) :
    LevelTests s A ((b + 1) * e) := by
  apply tests_of_residual s A hA (by positivity)
  intro c
  have hm := spell_mem_rows s c
  have hc := eval_replace_le (fun l => MatrixGlobal.LocalKind.Valid.contraction (hA l))
    (exactAdjoints_contraction A hA) (change_le s A hA he hrows) (spell s c)
  have hnorm := (norm_sub_le_norm_sub_add_norm_sub
    (eval (exactAdjoints A) (spell s c)) (eval A (spell s c)) 0)
  simp only [sub_zero, norm_sub_rev (eval (exactAdjoints A) _) (eval A _)] at hnorm
  have ht := hnorm.trans (add_le_add (hc.trans (mul_le_mul_of_nonneg_right (hletters _ hm) he))
    (hrows _ hm))
  rw [eval_spell s _ (exactAdjoints_transpose A hA), residual_exactAdjoints,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (scale_ge_one c))] at ht
  rw [add_mul, one_mul]
  exact (le_mul_of_one_le_left (norm_nonneg _) (scale_ge_one c)).trans ht

/-- Exact level tests and exact adjoints satisfy every emitted signed row. -/
theorem complete (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (hA : Typed A) (hUa : A .Ua = (A .U)ᵀ) (hJa : A .Ja = (A .J)ᵀ)
    (h : LevelTests s A 0) : ∀ p ∈ rows s, eval A p = 0 := by
  intro p hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  have hAeq : exactAdjoints A = A := by
    funext l
    cases l <;> simp [exactAdjoints, hUa, hJa]
  have ht := exactAdjoints_transpose A hA
  rw [hAeq] at ht
  rw [eval_spell s A ht]
  suffices hh : residual s A c = 0 by rw [hh, smul_zero]
  apply norm_le_zero_iff.mp
  cases c with
  | inverseU => simp [residual, mul_eq_one_comm.mp (hA .U : (A .U)ᵀ * A .U = 1)]
  | inverseJ => simp [residual, mul_eq_one_comm.mp h.tests.shift]
  | cover => exact h.tests.cover
  | symmetry i => exact h.tests.symm i
  | idempotence i => exact h.tests.idem i
  | commute i j => exact h.tests.comm i j
  | commuteE i => exact h.tests.commE i
  | commuteD i => exact h.tests.commD i
  | commuteJ i => exact h.tests.commJ i
  | decodeE i => exact h.tests.decodeE i
  | seed r => exact h.tests.rows r
  | pin i => exact h.tests.pins i
  | digit j r => exact h.digit j r

/-- The Frobenius error allowance for each numerical level test. -/
def soundFactor (n seedSize : ℕ) : ℝ := (rowBound n seedSize : ℝ) + 1

/-- Small signed rows imply exactly the stated numerical level tests with a
quadratic loss in level and seed size. The matrix types already hold exactly. -/
theorem sound (s : ListOfRows (d * (k * (n + 1)))) (A : Symbol d k → Mat N)
    (hA : Typed A) {e : ℝ} (he : 0 ≤ e)
    (hrows : ∀ p ∈ rows s, ‖eval A p‖ ≤ e) : LevelTests s A (soundFactor n s.size * e) := by
  apply sound_of_letters s A hA he (by positivity) hrows
  intro p hp
  exact_mod_cast (row_size_le s p hp).2

end Networks.MatrixRender

#print axioms Networks.MatrixRender.eval_spell
#print axioms Networks.MatrixRender.sound
#print axioms Networks.MatrixRender.complete
#print axioms Networks.MatrixRender.rowCount_le
#print axioms Networks.MatrixRender.row_size_le
