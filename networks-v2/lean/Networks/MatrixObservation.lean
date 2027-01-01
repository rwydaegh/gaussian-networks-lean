import Networks.MatrixSample
import Networks.MatrixForbiddenLanguage
import Networks.MatrixRenderSyntax
import Networks.MatrixBound

/-! Read all rank and bit registers on the same sequence of dyadic levels. -/
noncomputable section
namespace Networks.MatrixSample
open Matrix MatrixProgram MatrixPrinted MatrixTruncate MatrixBound MatrixAdmission
open scoped Matrix Matrix.Norms.Frobenius
variable {N d k m n : ℕ} {Q κ : Type}

abbrev Seeds (d k : ℕ) := ∀ n : ℕ, MatrixSeed.ListOfRows (d*(k*(n+1)))
abbrev Names (d : ℕ) := ℕ → Fin d → Capacity.QCode

/-- All information needed about the game list in the upper bound. -/
structure Gaps (g : Names d) (s : Seeds d k) (C : ℕ → ℝ) : Prop where
  size : Poly (fun n => ((s n).size : ℝ))
  penalty : Poly C
  gap : ∀ n u, ¬ Language g (List.ofFn u) → (s n).Gap u (C n)

/-- An execution prints one specified list at each depth. -/
structure Prints (p : Fixed Q (Symbol d k) κ) (L : ℕ) (s : Seeds d k) where
  positive : 0 < L
  path : ∀ n, Path (p.control (L*2^n)) n (L*2^n)
  covers : ∀ n row, row ∈ MatrixRender.rows (s n) →
    ∃ t < L*2^n-1, Emits (path n).script t row

/-- The semantics of the fixed signed row spelling on the typed letters. -/
def Decodes (s : Seeds d k) (a : ℕ → ℝ) : Prop :=
  ∀ (n m : ℕ) (A : Symbol d k → MatrixClock.Mat m),
    (∀ i, (Symbol.types i).localKind.Valid (A i)) → ∀ e : ℝ, 0 ≤ e →
    (∀ row ∈ MatrixRender.rows (s n), ‖MatrixPrintWords.eval A row‖ ≤ e) →
      LevelTests (s n) A (a n * e)

def coefficient (s : Seeds d k) (C : ℕ → ℝ) (n : ℕ) : ℝ :=
  MatrixForbidden.forbiddenFactor (s n) (C n) * MatrixForbidden.printedFactor (s n)^2

theorem coefficient_poly {g : Names d} {s : Seeds d k} {C : ℕ → ℝ} (h : Gaps g s C) :
    Poly (coefficient s C) :=
  MatrixForbidden.forbidden_coefficient_poly s C h.size h.penalty

theorem repair_poly (d k : ℕ) :
    Poly (fun n : ℕ => MatrixRepair.repairFactor (d*(k*(n+1)))) := by
  simp only [MatrixRepair.repairFactor, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (Poly.const 4 (by norm_num)).add ((Poly.const 1700 (by norm_num)).mul
    ((((Poly.const (d : ℝ) (by positivity)).mul
      ((Poly.const (k : ℝ) (by positivity)).mul (Poly.natCast.add (Poly.const 1 zero_le_one)))).add (Poly.const 1 zero_le_one)).pow 2))

theorem digit_poly (d k : ℕ) : Poly (digitFactor d k) :=
  (Poly.const _ (by positivity)).mul (((Poly.const 1 zero_le_one).add (repair_poly d k)).pow 2)

variable [Fintype Q] [Fintype κ]
variable (p : Fixed Q (Symbol d k) κ) (L : ℕ)

abbrev ambient := MatrixRank.system (Symbol.pins d k) p Symbol.types L
abbrev Point (N d k : ℕ) (Q κ : Type) := MatrixRank.Assignment N d k Q (Symbol d k) κ

def delta (x : Point N d k Q κ) := MatrixRank.error (Symbol.pins d k) p Symbol.types L x
def scale : ℝ := 818 * (L : ℝ)^7 * MatrixGlobal.controllerConstant p

theorem scale_nonneg : 0 ≤ scale p L :=
  mul_nonneg (by positivity) (MatrixGlobal.controllerConstant_nonneg p)

variable (x : Point N d k Q κ)

abbrev Clock := MatrixGlobal.RoundedClock (MatrixRank.globalAssignment x)
  (MatrixGlobal.error p Symbol.types L (MatrixRank.globalAssignment x))
abbrev Model (c : Clock p L x) (n : ℕ) :=
  MatrixGlobal.LocalLevel p Symbol.types L (MatrixRank.globalAssignment x) c n

theorem delta_nonneg : 0 ≤ delta p L x := Real.sqrt_nonneg _
theorem delta_sq : delta p L x ^ 2 = (ambient p L).defect x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem suberror : MatrixGlobal.error p Symbol.types L (MatrixRank.globalAssignment x) ≤
    delta p L x := MatrixRank.global_error_le (Symbol.pins d k) p Symbol.types L x

theorem tests_of_model {s : Seeds d k} {a : ℕ → ℝ} (hp : Prints p L s)
    (hd : Decodes s a) {c : Clock p L x} (M : Model p L x c n) :
    LevelTests (s n) M.model.X ((a n * scale p L) * 256^n * delta p L x) := by
  rw [mul_assoc (a n) (scale p L), mul_assoc (a n)]
  have he := delta_nonneg p L x
  have hc := scale_nonneg p L
  apply hd n M.c.dim M.model.X M.letter_kind _ (by positivity)
  intro r hr
  obtain ⟨t, ht, ht'⟩ := hp.covers n r hr
  exact (M.printed_row (hp.path n) ht ht').trans
    (mul_le_mul_of_nonneg_left (suberror p L x) (by
      change 0 ≤ scale p L * (256 : ℝ)^n
      positivity))

end Networks.MatrixSample
