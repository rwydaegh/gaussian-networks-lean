import Networks.ExactBoundaryGaussian

/-! Entropy difference for a labelled scalar receiver with fresh noise. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel Letters.ScoreTest Letters.Smoothed MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The label may give only partial information about the signal. -/
theorem labelled_gaussian_info {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {L : Ω → A} {X Z : Ω → Space n} (hL : Measurable L) (hX : Measurable X)
    (hZ : Measurable Z) (hz : μ.map Z = stdGaussian (Space n))
    (hind : IndepFun (fun w => (L w, X w)) Z μ)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    let I := info μ L (fun w => X w + Z w)
    I ≠ ∞ ∧ I.toReal = entropy μ X - entropyGiven μ L X := by
  let T := fun z : (A × Space n) × Space n => (z.1.1, z.1.2 + z.2)
  have ht : Measurable T := by unfold T; fun_prop
  have hm := hind.map_prod_eq_prod_map_map (hL.prodMk hX).aemeasurable hZ.aemeasurable
  have hj : μ.map (fun w => (L w, X w + Z w)) =
      (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, X p.1 + p.2)) := by
    calc
      _ = ((μ.map (fun w => (L w, X w))).prod (μ.map Z)).map T := by
        rw [← hm, Measure.map_map ht ((hL.prodMk hX).prodMk hZ)]
        rfl
      _ = _ := by
        have hp := Measure.map_prod_map μ (stdGaussian (Space n)) (hL.prodMk hX) measurable_id
        rw [Measure.map_id] at hp
        rw [hz, hp, Measure.map_map ht ((hL.prodMk hX).prodMap measurable_id)]
        rfl
  have ho : μ.map (fun w => X w + Z w) =
      (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2) := by
    have he := congrArg Measure.snd hj
    have hu : Measurable (fun w => X w + Z w) := hX.add hZ
    have hv : Measurable (fun p : Ω × Space n => X p.1 + p.2) :=
      (hX.comp measurable_fst).add measurable_snd
    have hl : Measurable (fun p : Ω × Space n => L p.1) := hL.comp measurable_fst
    rwa [Measure.snd_map_prodMk hL hu, Measure.snd_map_prodMk hl hv] at he
  dsimp only [info]
  rw [hj, ho]
  exact labelled_klDiv hL hX iX

end Networks.Exact.Phys
