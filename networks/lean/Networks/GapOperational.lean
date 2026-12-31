import Networks.GapConverse
import Networks.GapCoreYes
import Networks.GapLower

/-! From the finite projection and score comparison inputs to the
operational relay-network gap. -/

noncomputable section

namespace Networks.GapCore

open MeasureTheory

variable {J T : Type} [Fintype J] [Fintype T]

def benchmark (h : Users J T → ℚ) : ℝ :=
  ∑ i, Gap.gateRate (h i : ℝ)

def coreTarget (l : Links) : ℝ := ∑ i : Users J T, target l i

/-- The gate rates sum to within the chosen calibration error of the core
benchmark. The bound scales with the number of individual scalar users. -/
theorem benchmark_ge (l : Links) (h : Users J T → ℚ) {θ : ℝ}
    (hcal : ∀ i, target l i - θ ≤ Gap.gateRate (h i : ℝ)) :
    coreTarget (J := J) (T := T) l - θ * Fintype.card (Users J T) ≤ benchmark h := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcal i)
  simpa only [coreTarget, benchmark, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm θ] using hs

/-- The exact one-copy physical graph loses a constant rate per scalar user
when its projection defect obeys a uniform soundness bound and the finite
Gaussian score comparison holds. Neighborhood multiplicity, rather than
network size, enters the resulting label dependence price. -/
theorem no_capacity_le [LinearOrder T] [DecidableEq J] {E : EdgeSet J T}
    (hE : ∀ j, cliqueEdges j ⊆ E) (l : Links) {η κ δ K θ : ℝ}
    (hη : 0 ≤ η) (hκ : 3 * η ≤ κ) (hK : 0 ≤ K) (hD : Sound E δ)
    (hcmp : FiniteComparison (channel E l) E (coreTarget (J := J) (T := T) l) η κ K)
    (D : ℕ) (hDegree : ∀ v, (E.filter fun e => e.1 = v).card ≤ D)
    (h : Users J T → ℚ) (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (hcal : ∀ i, target l i - θ ≤ Gap.gateRate (h i : ℝ)) :
    (Gap.channel (channel E l) h).capacity ≤ benchmark h -
      (η*δ/4 - θ) * Fintype.card (Users J T) / (K + (D + 2 : ℕ) + 5) ∧
    (Gap.channel (channel E l) h).averageCapacity ≤ benchmark h -
      (η*δ/4 - θ) * Fintype.card (Users J T) / (K + (D + 2 : ℕ) + 5) := by
  have he := entropyPrice hE hη hκ hK hD hcmp
  exact Gap.capacity_le_of_entropyPrice (channel E l) h (fun _ => rfl) hh he
    (neighbors E) (self_mem_neighbors E) (gain_eq_zero_of_notMem_neighbors E l)
    (D+2) (neighbors_multiplicity E D hDegree) (benchmark_ge l h hcal)

/-- On a perfect projection graph the operational capacity is the sum of
the gate capacities for both the peak and expected block-power conventions. -/
theorem yes_capacity_eq [DecidableEq T] [DecidableEq J] (hT : 1 < Fintype.card T)
    {E : EdgeSet J T} (hp : Perfect E) (l : Links) (h : Users J T → ℚ)
    (hh : ∀ i, 0 < h i ∧ h i < 1) (hm : ∀ i, Gap.gateRate (h i : ℝ) < target l i) :
    (Gap.channel (channel E l) h).capacity = benchmark h ∧
    (Gap.channel (channel E l) h).averageCapacity = benchmark h := by
  apply Gap.capacity_eq_gate_sum_of_achievable
  exact Gap.lower (channel E l) h (target l) hh hm (achievable hT hp l) (fun _ => rfl)

end Networks.GapCore

#print axioms Networks.GapCore.no_capacity_le
#print axioms Networks.GapCore.yes_capacity_eq
