import Networks.MatrixPlan
import Networks.SeedEffective

/-! Specialize the uniform Boolean constraint construction to the language
of serialized prefixes of a computable sequence of rational points. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixPrinted MatrixAdmission MatrixBound
variable {d k : ℕ}

theorem effective (k : ℕ) {g : Names d} (hg : ∀ j, Computable (fun i => g i j)) :
    ∃ (S : Seed.Plan) (C : ℕ → ℝ),
      Complete g (specialize d k S.tests) ∧ Gaps g (specialize d k S.tests) C := by
  obtain ⟨S,A,hA,hseed⟩ := Seed.effective (language_re hg)
  exact ⟨S,_,specialize_seed g S.tests (S.price A) S.size_poly (S.price_poly hA.le) hseed k⟩

/-- The two directions use exactly the same program and seed list. -/
theorem effective_runs (hprint : ∀ S, Printable d k S)
    {g : Names d} (hg : ∀ j, Computable (fun i => g i j)) :
    ∃ (s : Seeds d k) (C : ℕ → ℝ) (Q κ : Type) (_ : Fintype Q) (_ : Fintype κ)
      (p : Fixed Q (Symbol d k) κ) (L : ℕ), Complete g s ∧ Gaps g s C ∧
      Nonempty (Runs p L s) := by
  obtain ⟨S,C,hcomp,hgap⟩ := effective k hg
  obtain ⟨Q,κ,hQ,hκ,p,L,h⟩ := printable_runs (hprint S)
  exact ⟨_,C,Q,κ,hQ,hκ,p,L,hcomp,hgap,h⟩

end Networks.MatrixSample
#print axioms Networks.MatrixSample.effective
#print axioms Networks.MatrixSample.effective_runs
