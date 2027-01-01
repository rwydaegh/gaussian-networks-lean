import Networks.HeatFaintReference
import Networks.HeatCovarianceInterference
import Networks.HeatDensityEntropy

/-! The covariance cap minimizes the relative entropy of the physical weak observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix
open scoped MatrixOrder

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Among positive definite references below the covariance cap, the
spectrally clipped reference gives the smallest divergence. -/
theorem heatFaintReference_densityKL_min {p : Ω → ℝ} (L : Ω → Space n)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hL : mean p L = 0)
    {s Q : ℝ} (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hRcap : R ≤ (1 + s * Q) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let X := fun ω => Real.sqrt s • L ω
    let B := 1 + s • spectralCap Q (covariance_posSemidef p L hp)
    densityKL (mixtureDensity p X 1) (gaussianDensity B) ≤
      densityKL (mixtureDensity p X 1) (gaussianDensity R) := by
  intro X B
  have hT := covariance_posSemidef p L hp
  have hB : B.PosDef := heatFaintReference_posDef hT hs hQ
  have hX : mean p X = 0 := by
    change mean p (fun ω => Real.sqrt s • L ω) = 0
    rw [mean_smul, hL, smul_zero]
  have hcov : covariance p X = s • covariance p L := by
    change covariance p (fun ω => Real.sqrt s • L ω) = _
    rw [covariance_smul, Real.sq_sqrt hs]
  have hKB := heat_reference X PosDef.one hB hp hp1 hX
  have hKR := heat_reference X PosDef.one hR hp hp1 hX
  rw [hcov, add_comm (s • covariance p L) 1] at hKB hKR
  have hcompare := heatFaintReference_residual_min hT hs hQ hR hRcap
  change Real.log B.det + (B⁻¹ * (1 + s • covariance p L - B)).trace ≤
    Real.log R.det + (R⁻¹ * (1 + s • covariance p L - R)).trace at hcompare
  linarith only [hKB, hKR, hcompare]

end Networks.Heat
