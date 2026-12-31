import Capacity.Halting
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-! A fixed family of heights from partial recursive rational enumeration. -/

namespace Networks.Range

open Capacity
open Nat.Partrec (Code)

/-- The rational input uses the surjective signed-fraction representation `QCode`. -/
def Semidecidable (P : ℕ → ℕ → ℚ → Prop) : Prop :=
  REPred (fun p : ℕ × ℕ × QCode => P p.1 p.2.1 p.2.2.val)

/-- The supremum of zero and the accepted rationals in the unit interval. -/
noncomputable def targetHeight (P : ℕ → ℕ → ℚ → Prop) (h j : ℕ) : ℝ :=
  sSup (insert 0 {x : ℝ | ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ P h j z ∧ x = (z : ℝ)})

theorem targetHeight_mem_Icc (P : ℕ → ℕ → ℚ → Prop) (h j : ℕ) :
    targetHeight P h j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold targetHeight
  have upper (x : ℝ)
      (hx : x ∈ insert (0 : ℝ) {y : ℝ | ∃ z : ℚ,
        0 ≤ z ∧ z ≤ 1 ∧ P h j z ∧ y = (z : ℝ)}) : x ≤ 1 := by
    rcases hx with rfl | ⟨z, _, hz, _, rfl⟩
    · exact zero_le_one
    · exact_mod_cast hz
  exact ⟨le_csSup ⟨1, upper⟩ (Set.mem_insert _ _),
    csSup_le ⟨0, Set.mem_insert _ _⟩ upper⟩

/-- The exponent of two in the level, with the factorization convention at zero. -/
def programIndex (h : ℕ) : ℕ := h.factorization 2

/-- Every natural number decodes to a partial recursive program. -/
def program (h : ℕ) : Code := Denumerable.ofNat Code (programIndex h)

/-- Query all slots of the program on input `(h,j)`. Each slot can emit a coded rational
or diverge. The slots are numbered by the `Denumerable` instance of `QCode`. -/
def programOutputs (c : Code) (h j : ℕ) (z : ℚ) : Prop :=
  ∃ k : QCode, ∃ n : ℕ, n ∈ c.eval (Encodable.encode (h, j, k)) ∧
    (Denumerable.ofNat QCode n).val = z

/-- Bound every output by the unit interval before taking the supremum. -/
def clipOutput (z : ℚ) : ℚ := max 0 (min 1 z)

/-- The fixed height at the level and slot specified by the grid. -/
noncomputable def height (h j : ℕ) : ℝ :=
  targetHeight (fun a b z => ∃ q, programOutputs (program a) a b q ∧ clipOutput q = z) h j

theorem height_mem_Icc (h j : ℕ) : height h j ∈ Set.Icc (0 : ℝ) 1 :=
  targetHeight_mem_Icc _ _ _

/-- For any program and level bound, a level past the bound selects that program. -/
theorem exists_large_program (c : Code) (H : ℕ) : ∃ h ≥ H, program h = c := by
  let e := Encodable.encode c
  refine ⟨2 ^ e * (2 * H + 1), ?_, ?_⟩
  · have hp : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    exact (show H ≤ 2 * H + 1 by omega).trans (by simpa using Nat.mul_le_mul_right (2*H+1) hp)
  · unfold program programIndex
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_two_dvd_bit1 H), Nat.add_zero]
    exact Denumerable.ofNat_encode c

private abbrev ProgramInput := ℕ × ℕ × QCode

/-- Compile a semidecision procedure into a code that emits exactly the accepted
rationals in the unit interval. -/
theorem exists_code_outputs {P : ℕ → ℕ → ℚ → Prop} (hP : Semidecidable P) :
    ∃ c : Code, ∀ h j z, programOutputs c h j z ↔ 0 ≤ z ∧ z ≤ 1 ∧ P h j z := by
  let zero : QCode := (0, 0, 0)
  let one : QCode := (1, 0, 0)
  let lo (p : ProgramInput) := decide (p.2.2.val < zero.val)
  let hi (p : ProgramInput) := decide (one.val < p.2.2.val)
  let test (p : ProgramInput) := Part.assert (P p.1 p.2.1 p.2.2.val) fun _ => Part.some ()
  let f (p : ProgramInput) : Part QCode :=
    bif lo p then Part.none else bif hi p then Part.none else (test p).map fun _ => p.2.2
  have hproj : Computable (fun p : ProgramInput => p.2.2) := Computable.snd.comp Computable.snd
  have hlo : Computable lo := QCode.lt_comp.comp hproj (Computable.const zero)
  have hhi : Computable hi := QCode.lt_comp.comp (Computable.const one) hproj
  have htest : Partrec test := hP
  have hf : Partrec f :=
    Partrec.cond hlo Partrec.none
      (Partrec.cond hhi Partrec.none (htest.map (hproj.comp Computable.fst).to₂))
  have zero_val : zero.val = 0 := by norm_num [zero, QCode.val]
  have one_val : one.val = 1 := by norm_num [one, QCode.val]
  have hf_spec (p : ProgramInput) (q : QCode) :
      q ∈ f p ↔ 0 ≤ p.2.2.val ∧ p.2.2.val ≤ 1 ∧ P p.1 p.2.1 p.2.2.val ∧ q = p.2.2 := by
    by_cases h0 : p.2.2.val < 0
    · simp [f, lo, zero_val, h0, not_le_of_gt h0]
    by_cases h1 : 1 < p.2.2.val
    · simp [f, lo, hi, zero_val, one_val, h0, h1, not_le_of_gt h1]
    simp [f, lo, hi, test, zero_val, one_val, h0, h1, le_of_not_gt h0, le_of_not_gt h1,
      Part.mem_map_iff, Part.mem_assert_iff, eq_comm]
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  have run (p : ProgramInput) : c.eval (Encodable.encode p) = (f p).map Encodable.encode := by
    rw [hc]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
  refine ⟨c, fun h j z => ⟨?_, ?_⟩⟩
  · rintro ⟨k, n, hn, hz⟩
    rw [run] at hn
    obtain ⟨q, hq, rfl⟩ := (Part.mem_map_iff _).1 hn
    rw [Denumerable.ofNat_encode] at hz
    obtain ⟨h0, h1, hp, rfl⟩ := (hf_spec (h, j, k) q).1 hq
    subst z
    exact ⟨h0, h1, hp⟩
  · rintro ⟨h0, h1, hp⟩
    obtain ⟨k, hk⟩ := QCode.surjective_val z
    refine ⟨k, Encodable.encode k, ?_, by simpa only [Denumerable.ofNat_encode] using hk⟩
    rw [run]
    apply (Part.mem_map_iff _).2
    exact ⟨k, (hf_spec (h, j, k) k).2 ⟨hk.symm ▸ h0, hk.symm ▸ h1, hk.symm ▸ hp, rfl⟩, rfl⟩

/-- The same level realizes every height requested by the semidecidable predicate. -/
theorem exists_large_height_eq {P : ℕ → ℕ → ℚ → Prop} (hP : Semidecidable P) (H : ℕ) :
    ∃ h ≥ H, ∀ j, height h j = targetHeight P h j := by
  obtain ⟨c, hc⟩ := exists_code_outputs hP
  obtain ⟨h, hH, hprog⟩ := exists_large_program c H
  refine ⟨h, hH, fun j => ?_⟩
  have clip_eq {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : clipOutput q = q := by
    simp [clipOutput, min_eq_right h1, max_eq_right h0]
  unfold height targetHeight
  congr 2
  ext x
  constructor
  · rintro ⟨z, _, _, ⟨q, hq, heq⟩, rfl⟩
    obtain ⟨h0, h1, hp⟩ := (hc h j q).1 (hprog ▸ hq)
    rw [clip_eq h0 h1] at heq
    exact ⟨q, h0, h1, hp, congrArg Rat.cast heq.symm⟩
  · rintro ⟨z, h0, h1, hp, rfl⟩
    exact ⟨z, h0, h1, ⟨z, hprog.symm ▸ (hc h j z).2 ⟨h0, h1, hp⟩, clip_eq h0 h1⟩, rfl⟩

end Networks.Range
