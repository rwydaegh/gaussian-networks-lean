import Networks.CoreKL
import Networks.Expansion

/-! Pricing a uniform projection defect. All rates are in ordinary nats,
while the projection reward and the two price coefficients are doubled. -/

noncomputable section

namespace Networks.GapCore

open Expansion Expansion.Projection MeasureTheory
open scoped ENNReal

variable {J T : Type} [Fintype J] [Fintype T] [LinearOrder T]

abbrev Vertex (J T : Type) := J × T
abbrev Users (J T : Type) := Vertex J T × Bool
abbrev EdgeSet (J T : Type) := Finset (Vertex J T × Vertex J T)

def cliqueEdges (j : J) : EdgeSet J T :=
  Expansion.clique (fun t : T => (j,t))

omit [Fintype J] in
private theorem cliqueEdges_first {e : Vertex J T × Vertex J T} {j : J}
    (he : e ∈ cliqueEdges j) : e.1.1 = j := by
  classical
  simp only [cliqueEdges, Expansion.clique, Finset.mem_image] at he
  obtain ⟨p, _, hp⟩ := he
  exact (congrArg (fun f : Vertex J T × Vertex J T => f.1.1) hp).symm

omit [Fintype J] in
private theorem cliqueEdges_disjoint :
    (Set.univ : Set J).PairwiseDisjoint (cliqueEdges (T := T)) := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    hij ((cliqueEdges_first hi).symm.trans (cliqueEdges_first hj))

variable {n : ℕ}

def defect (E : EdgeSet J T) (P : Vertex J T → Assignment (Fin n)) : ℝ :=
  (∑ j, Capacity.Edge.sqNorm ((∑ t, (P (j,t)).val) - 1)) +
    Expansion.loss E overlap P

def rankDeviation (P : Vertex J T → Assignment (Fin n)) : ℝ :=
  (∑ i, rank (P i)) - Fintype.card J

/-- The factor three arises because an edge lies in at most one designated
clique. It is independent of the number of cliques. -/
theorem rankDeviation_le (hn : 0 < n) (E : EdgeSet J T)
    (hE : ∀ j, cliqueEdges j ⊆ E) (P : Vertex J T → Assignment (Fin n)) :
    rankDeviation P ≤ -defect E P + 3 * Expansion.loss E overlap P := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let f : Vertex J T × Vertex J T → ℝ := fun e => overlap (P e.1) (P e.2)
  have he : Finset.univ.biUnion cliqueEdges ⊆ E := by
    intro e he
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
    exact hE j hj
  have hsum : (∑ j, Expansion.loss (cliqueEdges j) overlap P) ≤ Expansion.loss E overlap P := by
    change (∑ j, ∑ e ∈ cliqueEdges j, f e) ≤ ∑ e ∈ E, f e
    rw [← Finset.sum_biUnion (f := f) (by
      intro i _ j _ hij
      exact cliqueEdges_disjoint (Set.mem_univ i) (Set.mem_univ j) hij)]
    exact Finset.sum_le_sum_of_subset_of_nonneg he (fun e _ _ => overlap_nonneg _ _)
  have herror (j : J) : Capacity.Edge.sqNorm ((∑ t, (P (j,t)).val) - 1) =
      1 - (∑ t, rank (P (j,t))) + 2 * Expansion.loss (cliqueEdges j) overlap P :=
    clique_error (fun _ _ h => congrArg Prod.snd h) P
  unfold defect rankDeviation
  simp_rw [herror]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Fintype.sum_prod_type (fun i : J × T => rank (P i)),
    ← Finset.mul_sum]
  linarith only [hsum]

def reward (E : EdgeSet J T) (C η κ : ℝ) (P : Vertex J T → Assignment (Fin n)) : ℝ :=
  2 * C + η * rankDeviation P - κ * Expansion.loss E overlap P

/-- Uniform soundness, at all ranks and all positive dimensions. -/
def Sound (E : EdgeSet J T) (δ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : Vertex J T → Assignment (Fin n),
    δ * (Fintype.card (Vertex J T) : ℝ) ≤ defect E P

/-- An exact projection witness with the same rank fraction at every vertex. -/
def Perfect (E : EdgeSet J T) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ P : Vertex J T → Assignment (Fin n),
    (∀ v, rank (P v) = 1 / Fintype.card T) ∧
    (∀ e ∈ E, overlap (P e.1) (P e.2) = 0)

/-- Turn the doubled rank penalty into a loss per scalar user. There are
exactly two users per graph vertex. -/
theorem reward_le (hn : 0 < n) (E : EdgeSet J T) (hE : ∀ j, cliqueEdges j ⊆ E)
    {C η κ δ : ℝ} (hη : 0 ≤ η) (hκ : 3 * η ≤ κ) (hD : Sound E δ)
    (P : Vertex J T → Assignment (Fin n)) :
    reward E C η κ P / 2 ≤ C - (η * δ / 4) * Fintype.card (Users J T) := by
  have hprice := mul_le_mul_of_nonneg_left (rankDeviation_le hn E hE P) hη
  have hdefect := mul_le_mul_of_nonneg_left (hD n hn P) hη
  have hEprice := mul_le_mul_of_nonneg_right hκ
    (show 0 ≤ Expansion.loss E overlap P from Finset.sum_nonneg fun _ _ => overlap_nonneg _ _)
  have hnum : Fintype.card (Users J T) = 2 * Fintype.card (Vertex J T) := by simp [Users, Nat.mul_comm]
  rw [hnum, Nat.cast_mul, Nat.cast_ofNat]
  unfold reward
  linarith only [hprice, hdefect, hEprice]

/-- The finite-law analytic comparison on the current paired Gaussian core.
Its coefficient and the edge reserve are chosen uniformly over the graphs
in the hardness construction. The averages here are unconditional. -/
def FiniteComparison (H : ScalarIC (Users J T)) (E : EdgeSet J T)
    (C η κ K : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (ν : Measure (Users J T → Letters.Channel.Space n))
    [IsProbabilityMeasure ν],
    (∃ s : Set (Users J T → Letters.Channel.Space n), s.Finite ∧ ∀ᵐ w ∂ν, w ∈ s) →
    H.average ν (fun _ => id) → ScalarIC.totalCorrelation ν ≠ ∞ →
    ∃ P : Vertex J T → Assignment (Fin n),
      (∑ i, H.score ν i) ≤ (n : ℝ) * (reward E C η κ P / 2) +
        K * (ScalarIC.totalCorrelation ν).toReal

/-- The nonnegative target after the loss follows by testing the score
comparison on the zero-word product law. -/
theorem loss_nonneg {H : ScalarIC (Users J T)} {E : EdgeSet J T} (hE : ∀ j, cliqueEdges j ⊆ E)
    {C η κ δ K : ℝ} (hη : 0 ≤ η) (hκ : 3 * η ≤ κ) (hD : Sound E δ)
    (hcmp : FiniteComparison H E C η κ K) :
    0 ≤ C - (η * δ / 4) * Fintype.card (Users J T) := by
  let ν : Users J T → Measure (Letters.Channel.Space 1) := fun _ => Measure.dirac 0
  let μ := Measure.pi ν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  have hzero : ∀ᵐ w ∂μ, ∀ i, w i = 0 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    exact ((measurePreserving_eval ν i).measure_preimage
      (measurableSet_singleton (0 : Letters.Channel.Space 1)).compl.nullMeasurableSet).trans
      (by simp [ν])
  have hs : ∃ s : Set (Users J T → Letters.Channel.Space 1), s.Finite ∧ ∀ᵐ w ∂μ, w ∈ s :=
    ⟨{0}, Set.finite_singleton _, hzero.mono fun w hw => Set.mem_singleton_iff.mpr (funext hw)⟩
  have hp : H.average μ (fun _ => id) := by
    intro i
    have he : (fun w : Users J T → Letters.Channel.Space 1 => ‖w i‖ ^ 2) =ᵐ[μ] (fun _ => 0) :=
      hzero.mono fun w hw => by simp [hw i]
    refine ⟨(integrable_congr he).mpr (integrable_const 0), ?_⟩
    change (∫ w, ‖w i‖ ^ 2 ∂μ) ≤ _
    rw [integral_congr_ae he, integral_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast H.power_nonneg i)
  have hscore (i : Users J T) : H.score μ i = 0 := by
    have he : (fun w => H.signal w i) =ᵐ[μ] (fun w => H.interference w i) :=
      hzero.mono fun w hw => by simp [ScalarIC.interference, hw i]
    unfold ScalarIC.score Letters.Smoothed.entropy
    rw [← Letters.GaussianChannel.density_map _ (H.measurable_signal i),
      ← Letters.GaussianChannel.density_map _ (H.measurable_interference i), Measure.map_congr he, sub_self]
  have ht : ScalarIC.totalCorrelation μ = 0 := ScalarIC.totalCorrelation_pi ν
  obtain ⟨P,hP⟩ := hcmp Nat.one_pos μ hs hp (by rw [ht]; exact ENNReal.zero_ne_top)
  simp only [hscore, Finset.sum_const_zero, ht, ENNReal.toReal_zero, mul_zero, add_zero,
    Nat.cast_one, one_mul] at hP
  exact hP.trans (reward_le Nat.one_pos E hE hη hκ hD P)

/-- Soundness and the finite comparison give the entropy penalty for all
word laws, via the existing componentwise quantization theorem. -/
theorem entropyPrice {H : ScalarIC (Users J T)} {E : EdgeSet J T} (hE : ∀ j, cliqueEdges j ⊆ E)
    {C η κ δ K : ℝ} (hη : 0 ≤ η) (hκ : 3 * η ≤ κ) (hK : 0 ≤ K) (hD : Sound E δ)
    (hcmp : FiniteComparison H E C η κ K) :
    H.EntropyPrice (C - (η * δ / 4) * Fintype.card (Users J T)) K := by
  apply ScalarIC.FiniteEntropyPrice.entropyPrice
  refine ⟨loss_nonneg hE hη hκ hD hcmp,hK,?_⟩
  intro n hn ν _ hs hp ht
  obtain ⟨P,hP⟩ := hcmp hn ν hs hp ht
  exact hP.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (reward_le hn E hE hη hκ hD P) (Nat.cast_nonneg _)) _)

end Networks.GapCore
