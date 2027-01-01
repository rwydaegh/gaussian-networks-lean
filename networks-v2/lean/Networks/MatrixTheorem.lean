import Networks.MatrixRealizes
import Networks.MatrixCompilePlan

/-! The finite real rank body and its application to the fixed program grid. -/
namespace Networks.MatrixSample

theorem body {d : ℕ} {K : Set (Fin d → ℝ)}
    (hd : 0 < d) (hK : MatrixAdmission.Enumerated K) :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System d V J),
      S.Realizes K :=
  body_of_printable hd hK (MatrixCompile.printable d 18)

theorem grid :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System 9 V J),
      S.Realizes Range.programBody9 :=
  grid_of_printable (MatrixCompile.printable 9 18)

end Networks.MatrixSample
#print axioms Networks.MatrixSample.body
#print axioms Networks.MatrixSample.grid
