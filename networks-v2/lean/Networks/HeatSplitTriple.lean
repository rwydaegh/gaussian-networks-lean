import Networks.HeatSplitLaw

/-! Distribute a finite mixture through two successive additions of
independent noise. The statement permits arbitrary measurable receivers. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory LupinDiscrete
open scoped ENNReal

variable {Ω α β γ U V W : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace W] {p : Ω → ℝ}

theorem finite_prod_image (p : Ω → ℝ) (μ : Measure α) [IsProbabilityMeasure μ]
    {f : Ω × α → W} (hf : Measurable f) :
    ((law p).prod μ).map f =
      ∑ ω, ENNReal.ofReal (p ω) • μ.map (fun x => f (ω,x)) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs), lintegral_fintype,
    ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  apply Finset.sum_congr rfl
  intro ω _
  rw [law_apply_singleton,smul_apply, smul_eq_mul,
    Measure.map_apply (show Measurable (fun x => f (ω,x)) from hf.comp measurable_prodMk_left) hs,
    mul_comm]
  rfl

theorem triple_image (hp : p ∈ Posterior.simplex Ω)
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {f : Ω × α → U} {g : U × β → V} {h : V × γ → W}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    ((((((law p).prod μ).map f).prod ν).map g).prod ρ).map h =
      ∑ ω, ENNReal.ofReal (p ω) • ((μ.prod ν).prod ρ).map
        (fun z => h (g (f (ω,z.1.1),z.1.2),z.2)) := by
  let : IsProbabilityMeasure (law p) := law_probability hp
  let J := law p
  let F : ((Ω × α) × β) × γ → W := fun z => h (g (f z.1.1,z.1.2),z.2)
  have hF : Measurable F := by unfold F; fun_prop
  have he : (((J.prod μ).prod ν).prod ρ).map F =
      (((((J.prod μ).map f).prod ν).map g).prod ρ).map h := by
    have hp₁ : MeasurePreserving f (J.prod μ) ((J.prod μ).map f) := ⟨hf,rfl⟩
    have hp₂ : MeasurePreserving g (((J.prod μ).map f).prod ν)
        ((((J.prod μ).map f).prod ν).map g) := ⟨hg,rfl⟩
    have hp₃ := hp₂.comp (hp₁.prod (MeasurePreserving.id ν))
    have hr : MeasurePreserving h (((((J.prod μ).map f).prod ν).map g).prod ρ)
        ((((((J.prod μ).map f).prod ν).map g).prod ρ).map h) := ⟨hh,rfl⟩
    exact (hr.comp (hp₃.prod (MeasurePreserving.id ρ))).map_eq
  let G : Ω × ((α × β) × γ) → W := fun z => h (g (f (z.1,z.2.1.1),z.2.1.2),z.2.2)
  have hG : Measurable G := by unfold G; fun_prop
  have hu : MeasurePreserving F (((J.prod μ).prod ν).prod ρ)
      ((J.prod ((μ.prod ν).prod ρ)).map G) := by
    have h₁ := (measurePreserving_prodAssoc J μ ν).prod (MeasurePreserving.id ρ)
    have h₂ := measurePreserving_prodAssoc J (μ.prod ν) ρ
    have h₃ : MeasurePreserving G (J.prod ((μ.prod ν).prod ρ))
        ((J.prod ((μ.prod ν).prod ρ)).map G) := ⟨hG,rfl⟩
    exact h₃.comp (h₂.comp h₁)
  exact he.symm.trans (hu.map_eq.trans (finite_prod_image p _ hG))

end Networks.Heat.Split
