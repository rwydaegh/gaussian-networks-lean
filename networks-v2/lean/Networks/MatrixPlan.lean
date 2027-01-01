import Networks.MatrixFamily
import Networks.SeedPlan

/-! A single finite program for a fixed seed construction. The register
type, input register and command may depend on the machine and on the
chosen digit width. They are the same for every depth and every point. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixCompile MatrixPrinted MatrixAdmission MatrixBound
variable {d k : ℕ}

def Printable (d k : ℕ) (S : Seed.Plan) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (c : Command κ (Symbol d k)) (input : κ),
    Printer c input (specialize d k S.tests)

theorem printable_runs {S : Seed.Plan} (h : Printable d k S) :
    ∃ (Q κ : Type) (_ : Fintype Q) (_ : Fintype κ)
      (p : MatrixProgram.Fixed Q (Symbol d k) κ) (L : ℕ),
      Nonempty (Runs p L (specialize d k S.tests)) := by
  obtain ⟨κ,hκ,hdec,c,i,h⟩ := h
  obtain ⟨L,hL⟩ := runs_of_printer c i _ h
  exact ⟨Option (Option c.State), Option κ, inferInstance, inferInstance,(c.compile i).fixed L,L,hL⟩

end Networks.MatrixSample
#print axioms Networks.MatrixSample.printable_runs
