import Networks.HeatPredictFinite

/-! Conditional-mean bounds from a centered Gaussian comparison. -/

noncomputable section

open scoped BigOperators Classical
open Networks.Posterior Networks.HeatPosterior Letters.Channel

namespace Networks.Heat

variable {Ω U V J K : Type*}
variable [Fintype Ω] [Fintype U] [Fintype V] [Fintype J] [Fintype K]
variable {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The L² norm of the mean given a finite observation. -/
def predictedL2 (p : Ω → ℝ) (g : Ω → J) (X : Ω → E) : ℝ :=
  weightedL2 p (fun ω => meanGiven p g X (g ω))

omit [Fintype J] in
theorem predictedL2_nonneg (p : Ω → ℝ) (g : Ω → J) (X : Ω → E) :
    0 ≤ predictedL2 p g X :=
  weightedL2_nonneg _ _

omit [Fintype J] in
theorem predictedL2_add {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → J) (X Y : Ω → E) :
    predictedL2 p g (fun ω => X ω + Y ω) ≤ predictedL2 p g X + predictedL2 p g Y := by
  unfold predictedL2
  simp_rw [meanGiven_add]
  exact weightedL2_add hp _ _

/-- The two conditional means from a comparison coupling: the displacement
and the Gaussian coordinate, conditioned on the selected word. -/
structure PredictionSplit (p : Ω → ℝ) (g : Ω → U) (rest : Ω → J)
    (a : U → Space n) (B : Ω → Space n) (R S : ℝ) : Prop where
  exists_means : ∃ r z : U → Space n,
    (∀ y, marginal g p y ≠ 0 → r y + z y = a y + meanGiven p g B y) ∧
    (∑ ω, p ω • r (g ω)) = 0 ∧ weightedL2 p (r ∘ g) ≤ R ∧
    predictedL2 p rest (z ∘ g) ≤ S

theorem predictedL2_comp_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (g : Ω → J) (k : J → K) (X : Ω → Space n) :
    predictedL2 p (k ∘ g) X ≤ predictedL2 p g X :=
  weightedL2_meanGiven_comp_le hp g k X

/-- An observation which contains the other word controls its prediction from
the selected word. The residual of the Gaussian comparison pays the maximal
correlation factor. -/
theorem predictedL2_le_of_split {p : Ω → ℝ} {σ R S : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hσ : 0 ≤ σ)
    (g : Ω → U) (rest : Ω → J) (restB : Ω → K) (k : K → U)
    (hg : g = k ∘ restB) (hc : SmallCorrelation σ p g rest)
    (a : U → Space n) (B : Ω → Space n)
    (hB : (∑ ω, p ω • B ω) = 0)
    (h : PredictionSplit p g rest a B R S) :
    predictedL2 p rest (a ∘ g) ≤ σ * R + S + σ * predictedL2 p restB B := by
  obtain ⟨r, z, hmean, hcenter, hr, hz⟩ := h.exists_means
  let b := meanGiven p g B
  have hb : (∑ ω, p ω • b (g ω)) = 0 := (sum_smul_meanGiven hp g B).trans hB
  have herr := (smallCorrelation_meanGiven hp hσ g rest hc r hcenter).trans
    (mul_le_mul_of_nonneg_left hr hσ)
  have hcoarse : weightedL2 p (b ∘ g) ≤ predictedL2 p restB B := by
    change predictedL2 p g B ≤ _
    rw [hg]
    exact predictedL2_comp_le hp restB k B
  have hcond := (smallCorrelation_meanGiven hp hσ g rest hc b hb).trans
    (mul_le_mul_of_nonneg_left hcoarse hσ)
  have heq : ∀ u, meanGiven p rest (a ∘ g) u =
      meanGiven p rest (fun ω => r (g ω) + z (g ω) - b (g ω)) u := by
    intro u
    refine meanGiven_congr rest ?_ u
    intro ω hω
    have hgω := marginal_ne_zero_of_weight_ne_zero hp g hω
    rw [Function.comp_apply, hmean (g ω) hgω]
    exact (add_sub_cancel_right _ _).symm
  have hpoint : (fun ω => meanGiven p rest (a ∘ g) (rest ω)) =
      (fun ω => (meanGiven p rest (r ∘ g) (rest ω) +
        meanGiven p rest (z ∘ g) (rest ω)) +
        (-1 : ℝ) • meanGiven p rest (b ∘ g) (rest ω)) := by
    funext ω
    rw [heq]
    change meanGiven p rest (fun ω =>
      ((r ∘ g) ω + (z ∘ g) ω) - (b ∘ g) ω) (rest ω) = _
    rw [← meanGiven_smul, ← meanGiven_add, ← meanGiven_add]
    congr 1
    funext x
    simp [sub_eq_add_neg]
  unfold predictedL2 at hz ⊢
  rw [hpoint]
  refine (weightedL2_add hp _ _).trans ?_
  rw [weightedL2_smul hp, abs_neg, abs_one, one_mul]
  exact add_le_add ((weightedL2_add hp _ _).trans (add_le_add herr hz)) hcond

/-- Each of the two words lies in the other's conditioning observation.
Adding the resulting inequalities absorbs the two crossed conditional means. -/
theorem predictedL2_pair_le {p : Ω → ℝ} {σ R S : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / 2)
    (gA : Ω → U) (gB : Ω → V) (jA : Ω → J) (jB : Ω → K)
    (kA : K → U) (kB : J → V) (hA : gA = kA ∘ jB) (hB : gB = kB ∘ jA)
    (hcA : SmallCorrelation σ p gA jA) (hcB : SmallCorrelation σ p gB jB)
    (a : U → Space n) (b : V → Space n)
    (ha : (∑ ω, p ω • a (gA ω)) = 0) (hb : (∑ ω, p ω • b (gB ω)) = 0)
    (hsa : PredictionSplit p gA jA a (b ∘ gB) R S)
    (hsb : PredictionSplit p gB jB b (a ∘ gA) R S) :
    predictedL2 p jA (a ∘ gA) + predictedL2 p jB (b ∘ gB) ≤ 4 * (σ * R + S) := by
  have ha' := predictedL2_le_of_split hp hσ gA jA jB kA hA hcA a (b ∘ gB) hb hsa
  have hb' := predictedL2_le_of_split hp hσ gB jB jA kB hB hcB b (a ∘ gA) ha hsb
  have hn : 0 ≤ predictedL2 p jA (a ∘ gA) + predictedL2 p jB (b ∘ gB) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc := mul_nonneg (sub_nonneg.mpr hσ') hn
  linarith only [ha', hb', hc]

omit [Fintype J] in
/-- The conditional mean of a sum costs the sum of the predicted norms,
weighted by the absolute gains. -/
theorem predictedL2_weighted_sum_le {ι : Type*} {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (g : Ω → J) (s : Finset ι) (c : ι → ℝ)
    (X : ι → Ω → E) :
    predictedL2 p g (fun ω => ∑ i ∈ s, c i • X i ω) ≤
      ∑ i ∈ s, |c i| * predictedL2 p g (X i) := by
  unfold predictedL2
  simp_rw [meanGiven_sum, meanGiven_smul]
  refine (weightedL2_sum hp s (fun i ω => c i • meanGiven p g (X i) (g ω))).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => weightedL2_smul hp _ _

end Networks.Heat
