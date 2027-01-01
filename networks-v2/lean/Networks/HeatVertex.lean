import Networks.HeatFlowData
import Networks.HeatCovarianceInterference
import Networks.HeatConstants

/-! The two receivers of one physical pair. The noise matrices and
all references are given explicitly. The inputs A, B and L are centered
before calling these definitions. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin HeatFlow Matrix Letters.Channel

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

def dLoss (p : Ω → ℝ) (A B : Ω → Space n) : ℝ :=
  densityKL (mixtureDensity p (fun ω => A ω + B ω) 1)
    (gaussianDensity (1 + covariance p A + covariance p B))

def eLoss (p : Ω → ℝ) (A : Ω → Space n) : ℝ :=
  densityKL (mixtureDensity p A 1) (gaussianDensity (1 + covariance p A))

def replacementNoise (r t : ℝ) (Z : CovMatrix n) (u : ℝ) : CovMatrix n :=
  (r + u) • 1 + t • Z

def segmentNoise (r t : ℝ) (Z : CovMatrix n) (x : ℝ) : CovMatrix n :=
  1 + x • (replacementNoise r t Z ((1 / 100) * t) - 1)

/-- The four marginals, two short heat paths, and the final noise
segment of the finite-mixture comparison. -/
def localVertex (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) : LupinHeat.Vertex where
  hV := h0 (mixtureDensity p (fun ω => A ω + Real.sqrt t • L ω) (r • 1))
  hN := h0 (mixtureDensity p (fun ω => Real.sqrt t • L ω) (r • 1))
  hY := h0 (mixtureDensity p (fun ω => A ω + B ω) 1)
  hW := h0 (mixtureDensity p A 1)
  logV := Real.log (r • 1 + covariance p A + t • Z).det
  logN := Real.log (r • 1 + t • Z).det
  logY := Real.log (1 + covariance p A + covariance p B).det
  logW := Real.log (1 + covariance p A).det
  price := α * (covariance p A).trace + β * (covariance p B).trace
  d := dLoss p A B
  e := eLoss p A
  w := w
  V := fun u =>
    h0 (mixtureDensity p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)) -
    Real.log ((r + u) • 1 + covariance p A + t • Z).det
  U := fun u =>
    h0 (mixtureDensity p A (replacementNoise r t Z u)) -
    Real.log ((r + u) • 1 + covariance p A + t • Z).det
  P := fun x =>
    h0 (mixtureDensity p A (segmentNoise r t Z x)) -
    Real.log (segmentNoise r t Z x + covariance p A).det
  j := fun u => relativeFisher p A (replacementNoise r t Z u)
    ((r + u) • 1 + covariance p A + t • Z)

theorem localVertex_gaussian (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) :
    (localVertex p A B L r t α β Z w).gaussian =
      gaussianScore r α β (covariance p A) (covariance p B) (t • Z) := by
  simp only [localVertex, LupinHeat.Vertex.gaussian, gaussianScore]
  ring

theorem localVertex_V0 (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) :
    let v := localVertex p A B L r t α β Z w
    v.V 0 = v.hV - v.logV := by
  simp [localVertex]

theorem localVertex_P0 (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) :
    let v := localVertex p A B L r t α β Z w
    v.P 0 = v.hW - v.logW := by
  simp [localVertex, segmentNoise]

theorem localVertex_join (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w : ℝ) :
    let v := localVertex p A B L r t α β Z w
    v.P 1 = v.U ((1 / 100) * t) := by
  simp only [localVertex, segmentNoise, one_smul, add_comm (1 : CovMatrix n) (_ - 1), sub_add_cancel]
  simp [replacementNoise, add_assoc, add_comm]

theorem localVertex_replacement (p : Ω → ℝ) (A B L : Ω → Space n)
    (r t α β : ℝ) (Z : CovMatrix n) (w u : ℝ) :
    let v := localVertex p A B L r t α β Z w
    v.V u - v.U u =
      h0 (mixtureDensity p (fun ω => A ω + Real.sqrt t • L ω) ((r + u) • 1)) -
      h0 (mixtureDensity p A (replacementNoise r t Z u)) := by
  dsimp only [localVertex]
  ring

end Networks.Heat
