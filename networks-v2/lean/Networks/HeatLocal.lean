import Networks.HeatLocalEntropy
import Networks.LupinDiscrete

/-! Local total correlation and observation information for ambient word laws
carried by finite product alphabets. -/

noncomputable section

namespace Networks.Heat

open MeasureTheory ProbabilityTheory Posterior HeatPosterior LupinDiscrete
open scoped BigOperators Classical

section Restriction

variable {ι : Type*} {E : ι → Type*}

/-- Read the coordinates of a word in the chosen local set. -/
def restrictWords (s : Finset ι) (x : ∀ i, E i) (j : s) : E j := x j

@[fun_prop]
theorem measurable_restrictWords [∀ i, MeasurableSpace (E i)] (s : Finset ι) :
    Measurable (restrictWords (E := E) s) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

end Restriction

section LocalLaws

variable {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
    (T : ∀ i, Finset (E i))

/-- Restricting an ambient word law corresponds exactly to restricting its
finite alphabet law. -/
theorem map_restrict_law {p : (∀ i, Alphabet T i) → ℝ}
    (hp : p ∈ simplex (∀ i, Alphabet T i)) (s : Finset ι) :
    ((law p).map (embed T)).map (restrictWords s) =
      (law (marginal (restrictWords s) p)).map (embed (fun j : s => T j)) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  have hm : (law p).map (restrictWords (E := Alphabet T) s) =
      law (marginal (restrictWords s) p) := by
    rw [← law_mass ((law p).map (restrictWords s)),
      mass_map (law p) (measurable_restrictWords s), mass_law hp.1]
  calc
    _ = ((law p).map (restrictWords s)).map (embed (fun j : s => T j)) := by
      rw [Measure.map_map (measurable_restrictWords s) (embed_measurableEmbedding T).measurable,
        Measure.map_map (embed_measurableEmbedding (fun j : s => T j)).measurable
          (measurable_restrictWords s)]
      rfl
    _ = _ := by rw [hm]

private theorem entropy_congr_fintype {α : Type*} (p : α → ℝ) (F G : Fintype α) :
    @entropy α F p = @entropy α G p := by
  rw [Subsingleton.elim F G]

set_option maxHeartbeats 600000 in
theorem local_totalCorrelation_eq {p : (∀ i, Alphabet T i) → ℝ}
    (hp : p ∈ simplex (∀ i, Alphabet T i)) (s : Finset ι) :
    (ScalarIC.totalCorrelation (((law p).map (embed T)).map (restrictWords s))).toReal =
      tcOn (A := Alphabet T) id p s := by
  let : DecidableEq s := Classical.decEq s
  rw [map_restrict_law T hp s, totalCorrelation_map_law_eq _
    (marginal_simplex hp (restrictWords s))]
  unfold tcOn entOn
  simp_rw [marginal_comp]
  congr 1
  · simpa only [Function.comp_def, restrictWords, Function.eval, id_eq] using
      Finset.sum_coe_sort s (fun i => entropy (marginal (fun x : ∀ j, Alphabet T j => x i) p))
  · exact entropy_congr_fintype _ _ _

theorem local_totalCorrelation_ne_top {p : (∀ i, Alphabet T i) → ℝ}
    (hp : p ∈ simplex (∀ i, Alphabet T i)) (s : Finset ι) :
    ScalarIC.totalCorrelation (((law p).map (embed T)).map (restrictWords s)) ≠ ⊤ := by
  let : DecidableEq s := Classical.decEq s
  rw [map_restrict_law T hp s]
  exact totalCorrelation_map_law_ne_top _ (marginal_simplex hp (restrictWords s))

variable {κ : Type*} [Fintype κ]

set_option maxHeartbeats 600000 in
/-- Class information on a subset equals its entropy drop under finite conditioning. -/
theorem local_information_eq (w : κ → ℝ) (q : κ → (∀ i, Alphabet T i) → ℝ)
    (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hq : ∀ k, q k ∈ simplex (∀ i, Alphabet T i)) (s : Finset ι) :
    LupinMixture.information w (fun k => ((law (q k)).map (embed T)).map (restrictWords s)) =
      entOn (A := Alphabet T) id (fun x => ∑ k, w k * q k x) s -
        ∑ k, w k * entOn (A := Alphabet T) id (q k) s := by
  let : DecidableEq s := Classical.decEq s
  simp_rw [map_restrict_law T (hq _) s]
  rw [information_map_law_mix (fun j : s => T j) w _ hw hs
    (fun k => marginal_simplex (hq k) (restrictWords s))]
  unfold entOn
  have hproj : proj (A := Alphabet T) id s = restrictWords s := rfl
  simp_rw [hproj, marginal_mix]
  congr 1
  · exact entropy_congr_fintype _ _ _
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact entropy_congr_fintype _ _ _

end LocalLaws

section Cover

variable {ι : Type} [Fintype ι] {R : Type*} [Fintype R]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
    (S : R → Finset ι) (D : ℕ)
    (hcover : ∀ i, (Finset.univ.filter fun r => i ∈ S r).card ≤ D)

include hcover

/-- The first local bound in the heat argument, for the actual finitely supported word law. -/
theorem local_totalCorrelation_le (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ]
    (hμ : ∃ T : Set (∀ i, E i), T.Finite ∧ ∀ᵐ x ∂μ, x ∈ T) :
    (∑ r, (ScalarIC.totalCorrelation (μ.map (restrictWords (S r)))).toReal) ≤
      (D : ℝ) * (ScalarIC.totalCorrelation μ).toReal := by
  obtain ⟨T, p, hp, hm⟩ := exists_finite_alphabet μ hμ
  rw [← hm]
  simp_rw [local_totalCorrelation_eq T hp]
  rw [totalCorrelation_map_law_eq T hp]
  have h := sum_tcOn_le (A := Alphabet T) id hp S D hcover
  unfold tcOn at h
  rw [entOn_univ id Function.injective_id] at h
  exact h

variable {κ : Type*} [Fintype κ]

/-- The second local bound in the heat argument, for the ambient posterior mixture. -/
theorem local_information_le (T : ∀ i, Finset (E i))
    (w : κ → ℝ) (q : κ → (∀ i, Alphabet T i) → ℝ)
    (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hq : ∀ k, q k ∈ simplex (∀ i, Alphabet T i)) :
    (∑ r, LupinMixture.information w (fun k =>
      ((law (q k)).map (embed T)).map (restrictWords (S r)))) ≤
      (D : ℝ) * (LupinMixture.information w (fun k => (law (q k)).map (embed T)) +
        (ScalarIC.totalCorrelation (LupinMixture.mix w
          (fun k => (law (q k)).map (embed T)))).toReal) := by
  have hw' : w ∈ simplex κ := ⟨fun k => (hw k).le, hs⟩
  simp_rw [local_information_eq T w q hw hs hq]
  rw [information_map_law_mix T w q hw hs hq, mix_map_law T w q hw'.1 hq,
    totalCorrelation_map_law_eq T (simplex_mix hw' hq)]
  have h := sum_entropy_drop_on_le (A := Alphabet T) id hw' hq S D hcover
  dsimp only at h
  simp_rw [tcOn, entOn_univ id Function.injective_id] at h
  exact h

end Cover

end Networks.Heat
