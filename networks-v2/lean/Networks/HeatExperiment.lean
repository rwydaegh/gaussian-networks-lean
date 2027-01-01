import Networks.HeatVertex
import Networks.HeatCovariancePosterior
import Networks.HeatSpectral
import Networks.HeatLocalGraph

/-! A centered finite posterior and the quantities used in its local entropy estimates. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin HeatFlow Matrix Letters.Channel HeatPosterior LupinDiscrete MeasureTheory
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}

/-- The posterior is over the original finite sender alphabets. Each
coordinate is scaled and centered separately by the map `emit`. -/
structure Experiment (V : Type) [Fintype V] [DecidableEq V]
    (n Δ : ℕ) (ε : ℝ) (l : Links) (T : ℝ) where
  hn : 0 < n
  reg : Regime Δ ε l T
  E : Finset (V × V)
  hE : Bounded Δ E
  S : V × Bool → Finset (Space n)
  q : (∀ j, Alphabet S j) → ℝ
  hq : q ∈ Posterior.simplex (∀ j, Alphabet S j)
  emit : ∀ j, Alphabet S j → Space n
  centered : ∀ j, mean q (fun ω => emit j (ω j)) = 0
  corr : ∀ (i : V) (j : V × Bool), j ∈ senders E i →
    SmallCorrelation (sigma ε l T) q (fun ω => ω j) (proj id ((senders E i).erase j))

namespace Experiment

variable (X : Experiment V n Δ ε l T)

abbrev Atom := ∀ j, Alphabet X.S j

def Q : Measure (V × Bool → Space n) := (law X.q).map (embed X.S)
def A (i : V) (ω : X.Atom) : Space n := X.emit (i,false) (ω (i,false))
def B (i : V) (ω : X.Atom) : Space n := X.emit (i,true) (ω (i,true))
def L (i : V) : X.Atom → Space n := interferenceWord X.E (physicalXi l) X.A X.B i
def C (i : V) : CovMatrix n := covariance X.q (X.A i)
def S₂ (i : V) : CovMatrix n := covariance X.q (X.B i)
def H (i : V) : CovMatrix n := covariance X.q (X.L i)

theorem hC (i : V) : (X.C i).PosSemidef := covariance_posSemidef X.q (X.A i) X.hq.1
theorem hS (i : V) : (X.S₂ i).PosSemidef := covariance_posSemidef X.q (X.B i) X.hq.1
theorem hH (i : V) : (X.H i).PosSemidef := covariance_posSemidef X.q (X.L i) X.hq.1

def Z (i : V) := Heat.spectralCap (3 / 20) (X.hH i)
def w (i : V) := spectralExcess (1 / 10) ((X.hC i).add (X.hS i))
def d (i : V) := dLoss X.q (X.A i) (X.B i)
def e (i : V) := eLoss X.q (X.A i)
def D (i : V) := tcOn (A := Alphabet X.S) id X.q (senders X.E i)
def B₀ (i : V) : ℝ := ∑ j ∈ neighborhood X.E i, (X.d j + physicalT l * X.e j + X.w j)
def P (i : V) := thresholdAt T (X.hC i)
def F (i : V) : ℝ := X.B₀ i + physicalT l * T *
  (((1 - X.P i) * X.C i).trace + (X.P i * X.H i).trace)
def Fstar (i : V) : ℝ := X.F i + X.D i / sigma ε l T ^ 2

def vertex (i : V) (α β : ℝ) : LupinHeat.Vertex :=
  localVertex X.q (X.A i) (X.B i) (X.L i) (physicalR l) (physicalT l) α β (X.Z i) (X.w i)

theorem A_centered (i : V) : mean X.q (X.A i) = 0 := X.centered (i,false)
theorem B_centered (i : V) : mean X.q (X.B i) = 0 := X.centered (i,true)

theorem D_nonneg (i : V) : 0 ≤ X.D i :=
  sub_nonneg.mpr (entOn_upper (A := Alphabet X.S) id X.hq (senders X.E i))

theorem covariance_bounds (i : V) :
    let T₀ := X.S₂ i + incomingCovariance (incoming X.E) (physicalXi l) X.C i
    let κ := contraction Δ ε l T
    (X.H i - κ • T₀).PosSemidef ∧ ((2 - κ) • T₀ - X.H i).PosSemidef := by
  exact interferenceCovarianceComparison_of_localCorrelation X.E X.hE X.q X.hq.1 X.hq.2
    X.reg.sigma_pos.le X.reg.links.xi_pos.le (Alphabet X.S) id X.emit i (X.corr i)

/-- The weak-observation estimate for the actual interfering sum. -/
def Faint (C₀ : ℝ) : Prop :=
  ∀ (i : V) (s : ℝ), 0 < s → s ≤ 1 / (6 * ((Δ : ℝ) + 1)) →
    densityKL (mixtureDensity X.q (fun ω => Real.sqrt s • X.L i ω) 1)
      (gaussianDensity (1 + s • X.Z i)) ≤
    C₀ * (s * (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (s + physicalXi l) * X.e j)) + X.D i)

/-- The stronger individual estimate that gives the extra factor of s
on the divergence of W. -/
def FaintB (C₀ : ℝ) : Prop :=
  ∀ (i : V) (s : ℝ), 0 < s → s ≤ 1 / 6 →
    densityKL (mixtureDensity X.q (fun ω => Real.sqrt s • X.B i ω) 1)
      (gaussianDensity (1 + s • Heat.spectralCap (1 / 10) (X.hS i))) ≤
    C₀ * (s * (X.d i + X.w i + s * X.e i + X.D i))

end Experiment
end Networks.Heat
