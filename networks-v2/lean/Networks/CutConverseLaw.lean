import Networks.AccountingCut
import Networks.FullRelayModel

/-! Information and independence for a uniformly sampled channel use. -/
noncomputable section

namespace Networks.CutConverse

open MeasureTheory ProbabilityTheory InformationTheory Letters.ScoreTest
open scoped ENNReal ProbabilityTheory

variable {Ω T A B D : Type} [MeasurableSpace Ω] [MeasurableSpace T]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If each use has the same independent noise law, randomly choosing a use
preserves independence, including from the time index itself. -/
theorem time_joint {τ : Measure T} [IsProbabilityMeasure τ] {ν : Measure B}
    [IsProbabilityMeasure ν] {f : T × Ω → A} {z : T × Ω → B}
    (hf : Measurable f) (hz : Measurable z)
    (hi : ∀ t, IndepFun (fun w => f (t,w)) (fun w => z (t,w)) μ)
    (hl : ∀ t, μ.map (fun w => z (t,w)) = ν) :
    (τ.prod μ).map (fun w => (f w, z w)) = ((τ.prod μ).map f).prod ν := by
  refine Measure.ext_prod fun {s u} hs hu => ?_
  rw [Measure.map_apply (hf.prodMk hz) (hs.prod hu), Measure.prod_prod,
    Measure.map_apply hf hs, Measure.prod_apply ((hf.prodMk hz) (hs.prod hu)),
    Measure.prod_apply (hf hs), ← lintegral_mul_const' _ _ (measure_ne_top ν u)]
  apply lintegral_congr_ae
  filter_upwards with t
  change μ ((fun w => f (t,w)) ⁻¹' s ∩ (fun w => z (t,w)) ⁻¹' u) =
    μ ((fun w => f (t,w)) ⁻¹' s) * ν u
  rw [(hi t).measure_inter_preimage_eq_mul s u hs hu, ← hl t,
    Measure.map_apply (show Measurable (fun w => z (t,w)) from hz.comp (measurable_const.prodMk measurable_id)) hu]

theorem time_indep {τ : Measure T} [IsProbabilityMeasure τ] {ν : Measure B}
    [IsProbabilityMeasure ν] {f : T × Ω → A} {z : T × Ω → B}
    (hf : Measurable f) (hz : Measurable z)
    (hi : ∀ t, IndepFun (fun w => f (t,w)) (fun w => z (t,w)) μ)
    (hl : ∀ t, μ.map (fun w => z (t,w)) = ν) :
    IndepFun f z (τ.prod μ) ∧ (τ.prod μ).map z = ν := by
  have hj := time_joint (τ := τ) hf hz hi hl
  have h : (τ.prod μ).map z = ν := by
    have hh := congrArg (Measure.map Prod.snd) hj
    rw [Measure.map_map measurable_snd (hf.prodMk hz)] at hh
    have : IsProbabilityMeasure ((τ.prod μ).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact hh.trans measurePreserving_snd.map_eq
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hz.aemeasurable).mpr
    (by rw [h]; exact hj), h⟩

omit [IsProbabilityMeasure μ] in
theorem info_comp {ν : Measure T} {g : Ω → T} {x : T → A} {y : T → B}
    (hg : MeasurePreserving g μ ν) (hx : Measurable x) (hy : Measurable y) :
    info μ (x ∘ g) (y ∘ g) = info ν x y := by
  unfold info
  rw [← hg.map_eq, Measure.map_map (hx.prodMk hy) hg.measurable,
    Measure.map_map hx hg.measurable, Measure.map_map hy hg.measurable]
  rfl

theorem conditionalInfo_comp [StandardBorelSpace B] [Nonempty B]
    {ν : Measure T} [IsProbabilityMeasure ν] {g : Ω → T} {x : T → A} {y : T → B} {d : T → D}
    (hg : MeasurePreserving g μ ν) (hx : Measurable x) (hy : Measurable y) (hd : Measurable d) :
    conditionalInfo μ (x ∘ g) (y ∘ g) (d ∘ g) = conditionalInfo ν x y d := by
  have hc : ⇑(condDistrib y d ν) =ᵐ[μ.map (d ∘ g)] ⇑(condDistrib (y ∘ g) (d ∘ g) μ) := by
    have he := hg.map_eq
    subst ν
    exact condDistrib_map hd.aemeasurable hy.aemeasurable hg.measurable.aemeasurable
  have hpair := (hx.comp hg.measurable).prodMk (hd.comp hg.measurable)
  let J := μ.map (fun w => ((x ∘ g) w, (d ∘ g) w))
  have hs : J.map Prod.snd = μ.map (d ∘ g) := by
    unfold J
    rw [Measure.map_map measurable_snd hpair]
    rfl
  rw [← hs] at hc
  let L : Kernel (A × D) B := (condDistrib y d ν).comap Prod.snd measurable_snd
  let R : Kernel (A × D) B := (condDistrib (y ∘ g) (d ∘ g) μ).comap Prod.snd measurable_snd
  have hk : ⇑L =ᵐ[J] ⇑R := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hc] with p hp
    exact hp
  have h1 : ν.map (fun w => (x w, d w)) = J := by
    rw [← hg.map_eq, Measure.map_map (hx.prodMk hd) hg.measurable]
    rfl
  have h2 : ν.map (fun w => ((x w, d w), y w)) =
      μ.map (fun w => (((x ∘ g) w, (d ∘ g) w), (y ∘ g) w)) := by
    rw [← hg.map_eq, Measure.map_map ((hx.prodMk hd).prodMk hy) hg.measurable]
    rfl
  unfold conditionalInfo
  rw [h1, h2]
  exact congrArg (klDiv _) (Measure.compProd_congr hk).symm

end Networks.CutConverse
