import Networks.SeedEffective
import Networks.SeedComplex
import Networks.SeedRowsSupport

/-! The finite list statement with one common polynomial bound on size and
reciprocal separation. A violation may be either a printed row or an input pin.
The separate primitive counter implementation consumes the same list. -/

noncomputable section
namespace Networks.Seed
open MatrixSeed SeedRows MatrixBound
open scoped Matrix Matrix.Norms.Frobenius
variable {m N : ℕ}

def Formats (s : ListOfRows m) : Prop :=
  ∀ p ∈ s.rows, SeedRows.Polynomial.Bounded p 18 3 ∧
    ∃ (q : SeedRows.Polynomial (Fin 4)) (σ : Fin 4 → Fin s.L),
      q ∈ formatCatalogue ∧ SeedRows.rename σ q = p

theorem Plan.formats (S : Plan) (m : ℕ) : Formats (S.tests m) := by
  intro p hp
  exact ⟨row_bounded (S.program m) (S.vars m) (S.rows m) hp,
    row_format (S.program m) (S.vars m) (S.rows m) hp⟩

private theorem complexify_word {ι : Type} (Z : ι → SeedSigns.Mat N) (w : List ι) :
    SeedComplex.word (SeedSigns.complexify N ∘ Z) w =
      SeedSigns.complexify N (MatrixPrintWords.word Z w) := by
  induction w with
  | nil => simp [SeedComplex.word, MatrixPrintWords.word]
  | cons i w ih => simp [SeedComplex.word, MatrixPrintWords.word, ih]

private theorem complexify_eval {ι : Type} (Z : ι → SeedSigns.Mat N)
    (p : SeedRows.Polynomial ι) :
    SeedComplex.eval (SeedSigns.complexify N ∘ Z) p =
      SeedSigns.complexify N (MatrixPrintWords.eval Z p) := by
  induction p with
  | nil => simp [SeedComplex.eval, MatrixPrintWords.eval]
  | cons a p ih =>
    obtain ⟨b,w⟩ := a
    cases b <;> simp only [SeedComplex.eval, MatrixPrintWords.eval, MatrixPrintWords.signed,
      complexify_word, ih, map_add, map_neg, Bool.false_eq_true, ↓reduceIte]

private theorem complexify_pin (s : ListOfRows m) (x : Fin m → Bool)
    (Z : Fin s.L → SeedSigns.Mat N) (i : Fin m) :
    SeedComplex.pin s x (SeedSigns.complexify N ∘ Z) i =
      SeedSigns.complexify N (Z (Fin.castLE s.slots i) - (if x i then 1 else 0)) := by
  cases h : x i <;> simp only [SeedComplex.pin, Function.comp_apply, h, Bool.false_eq_true,
    ↓reduceIte, map_sub, map_one, map_zero]

private theorem complexify_norm (M : SeedSigns.Mat N) :
    SeedComplex.normalizedNorm (SeedSigns.complexify N M) = ‖M‖ / Real.sqrt N := by
  have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (SeedSigns.complexify_norm_sq M)
  rw [SeedComplex.normalizedNorm, h]

def RealViolation (s : ListOfRows m) (x : Fin m → Bool) (a : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ Z : Fin s.L → SeedSigns.Mat N, (∀ i, Capacity.Edge.IsProjection (Z i)) →
    (∃ row ∈ s.rows, a ≤ ‖MatrixPrintWords.eval Z row‖ / Real.sqrt N) ∨
    (∃ i, a ≤ ‖Z (Fin.castLE s.slots i) - (if x i then 1 else 0)‖ / Real.sqrt N)

def ComplexViolation (s : ListOfRows m) (x : Fin m → Bool) (a : ℝ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ Z : Fin s.L → SeedComplex.Mat N, (∀ i, SeedComplex.IsProjection (Z i)) →
    (∃ row ∈ s.rows, a ≤ SeedComplex.normalizedNorm (SeedComplex.eval Z row)) ∨
    (∃ i, a ≤ SeedComplex.normalizedNorm (SeedComplex.pin s x Z i))

theorem ComplexViolation.real {s : ListOfRows m} {x : Fin m → Bool} {a : ℝ}
    (h : ComplexViolation s x a) : RealViolation s x a := by
  intro N hN Z hZ
  have hc (i) : SeedComplex.IsProjection (SeedSigns.complexify N (Z i)) := by
    constructor
    · change (SeedSigns.complexify N (Z i))ᴴ = _
      rw [← SeedSigns.complexify_transpose, (hZ i).1]
    · rw [← map_mul, (hZ i).2]
  simpa only [complexify_eval, complexify_pin, complexify_norm] using
    h N hN (SeedSigns.complexify N ∘ Z) hc

/-- A common monomial dominates both the number of printed symbols and
the reciprocal-gap coefficient for every input length. -/
theorem Plan.envelope (S : Plan) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C q : ℕ, 0 < C ∧ ∀ m : ℕ,
      let U := (C : ℝ) * ((m : ℝ) + 2)^q
      1 ≤ U ∧ ((S.tests m).size : ℝ) ≤ U ∧ |S.price A m| ≤ U := by
  have h := (Poly.const 1 (by norm_num)).add (S.size_poly.add (S.price_poly hA))
  obtain ⟨_,K,hK,q,hq⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_gt K
  refine ⟨C,q,Nat.cast_pos.mp (hK.trans_lt hC),fun m => ?_⟩
  have hupper : K * ((m : ℝ) + 1)^q ≤ (C : ℝ) * ((m : ℝ) + 2)^q :=
    mul_le_mul hC.le (pow_le_pow_left₀ (by positivity) (by linarith) q)
      (by positivity) (Nat.cast_nonneg _)
  have he := (hq m).trans hupper
  have hp := (S.price_poly hA).nonneg m
  have hs : (0 : ℝ) ≤ (S.tests m).size := Nat.cast_nonneg _
  dsimp only
  rw [abs_of_nonneg hp]
  exact ⟨by linarith only [he, hp, hs], by linarith only [he, hp], by linarith only [he, hs]⟩

/-- A fixed machine generates bounded-format tests at every length.
The same separation holds for real and complex projections. -/
theorem finite_lists {W : List Bool → Prop} (hW : REPred W) :
    ∃ (S : Plan) (C q : ℕ), 0 < C ∧ ∀ m : ℕ,
      let U := (C : ℝ) * ((m : ℝ) + 2)^q
      ((S.tests m).size : ℝ) ≤ U ∧ Formats (S.tests m) ∧
      ∀ x : Fin m → Bool,
        (W (List.ofFn x) → (S.tests m).Perfect x) ∧
        (¬ W (List.ofFn x) →
          RealViolation (S.tests m) x (1 / (U+1)^2) ∧
          ComplexViolation (S.tests m) x (1 / (U+1)^2)) := by
  obtain ⟨S,A,hA,h⟩ := effective hW
  obtain ⟨C,q,hC,hU⟩ := S.envelope hA.le
  refine ⟨S,C,q,hC,fun m => ?_⟩
  let U := (C : ℝ) * ((m : ℝ) + 2)^q
  obtain ⟨hone,hsize,hprice⟩ := hU m
  refine ⟨hsize,S.formats m,fun x => ⟨(h m x).1,fun hn => ?_⟩⟩
  have hc : ComplexViolation (S.tests m) x (1 / (U+1)^2) :=
    fun _ hN Z hZ => SeedComplex.exists_normalized_violation
      (SeedComplex.complexGap_of_gap ((h m x).2 hn)) hone hprice hsize hN Z hZ
  exact ⟨hc.real, hc⟩

end Networks.Seed

#print axioms Networks.Seed.finite_lists
