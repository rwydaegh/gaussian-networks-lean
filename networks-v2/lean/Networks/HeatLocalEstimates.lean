import Networks.HeatAssembly
import Networks.HeatNoise
import Networks.HeatSplit
import Networks.HeatCrossExperiment

/-! Local entropy comparison at a fixed degree. The only coefficients
combined here are the costs of the weak observation, the covariance
cross terms and the replacement on the short segment. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Set

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}

def localBudget (Cweak Ccross Crep : ℝ) : ℝ :=
  max (8 * Cweak) (max (8 + 2 * Ccross) Crep)

theorem localBudget_nonneg {Cweak : ℝ} (Ccross Crep : ℝ) (hw : 0 ≤ Cweak) :
    0 ≤ localBudget Cweak Ccross Crep :=
  le_trans (mul_nonneg (by norm_num) hw) (le_max_left _ _)

namespace Experiment

variable (X : Experiment V n Δ ε l T)

/-- A replacement at any intermediate variance. This condition refers
to the actual densities and Fisher matrix defined in HeatVertex. -/
def Replacement (C : ℝ) : Prop :=
  ∀ (i : V) (α β : ℝ) (u : ℝ), u ∈ Icc 0 ((1 / 100) * physicalT l) →
    let v := X.vertex i α β
    v.V u - v.U u ≤
      C * (ε * X.Fstar i + Real.sqrt (ε * physicalT l * X.Fstar i * v.j u))

/-- The three local heat-flow facts. Each statement concerns a path
with the actual finite mixture and its physical covariance. -/
structure Flow (Ccross : ℝ) : Prop where
  paths : ∀ i α β, LupinHeat.Paths (X.vertex i α β) (1 / 100) (physicalT l)
  lower : ∀ i α β u, u ∈ Ioo 0 ((1 / 100) * physicalT l) →
    -((8 + 2 * Ccross) * ε * X.Fstar i) ≤ deriv (X.vertex i α β).V u
  segment : ∀ i α β u, u ∈ Ioo (0 : ℝ) 1 →
    ∃ J : ℝ, 0 ≤ J ∧ deriv (X.vertex i α β).P u ≤ -(33 / 100) * physicalT l * J ∧
      X.e i ≤ (11 / 5) * (J + X.w i)

theorem local_of_flow {Cweak Ccross Crep : ℝ} (hweak : 0 ≤ Cweak)
    (hfaint : X.Faint Cweak) (hcross : X.Cross Ccross)
    (hflow : X.Flow Ccross) (hrep : X.Replacement Crep) :
    X.Local (localBudget Cweak Ccross Crep) (11 / 5) := by
  let C := localBudget Cweak Ccross Crep
  have hw : 8 * Cweak ≤ C := le_max_left _ _
  have hx : 8 + 2 * Ccross ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hr : Crep ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  intro i α β
  have hε := X.reg.eps_pos.le
  have hF := X.Fstar_nonneg i
  refine ⟨hflow.paths i α β, X.d_nonneg i, X.D_nonneg i, X.w_le_B₀ i, X.B₀_le_F i,
    ?_, ?_, hflow.segment i α β, ?_, ?_⟩
  · intro u hu
    exact (hrep i α β u hu).trans (mul_le_mul_of_nonneg_right hr
      (add_nonneg (mul_nonneg hε hF) (Real.sqrt_nonneg _)))
  · intro u hu
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx hε) hF)) (hflow.lower i α β u hu)
  · have hb := add_nonneg (mul_nonneg
      (add_nonneg X.reg.links.t_pos.le X.reg.links.xi_pos.le) (X.B₀_nonneg i)) (X.D_nonneg i)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hw hb) _).trans
      (X.noise_le hweak hfaint i α β)
  · have hu := X.output_le i α β Ccross (X.cross_output hcross i)
    have h₂ : 2 * Ccross ≤ C := by linarith only [hx]
    exact hu.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hε) hF) _)

end Experiment
end Networks.Heat
