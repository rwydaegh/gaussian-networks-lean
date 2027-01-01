import Networks.CoreKL

/-! Adding independent noise at each sender contracts total correlation.
The joint input law may have infinite total correlation. -/

noncomputable section

namespace Networks.Heat.Split

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem map_add_eval (μ : Measure (ι → Space n))
    (ν : ι → Measure (Space n)) [∀ i, IsProbabilityMeasure (ν i)] (i : ι) :
    ((μ.prod (Measure.pi ν)).map (fun y => y.1 + y.2)).map (Function.eval i) =
      ((μ.map (Function.eval i)).prod (ν i)).map (fun y => y.1 + y.2) := by
  have he := Measure.map_prod_map μ (Measure.pi ν)
    (measurable_pi_apply i) (measurable_pi_apply i)
  rw [(measurePreserving_eval ν i).map_eq] at he
  rw [he, Measure.map_map (measurable_pi_apply i) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Smoothing a product law gives the product of the smoothed marginals. -/
theorem pi_map_add (ν Γ : ι → Measure (Space n))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (Γ i)] :
    ((Measure.pi ν).prod (Measure.pi Γ)).map (fun y => y.1 + y.2) =
      Measure.pi (fun i => ((ν i).prod (Γ i)).map (fun y => y.1 + y.2)) := by
  have hp := measurePreserving_arrowProdEquivProdArrow (Space n) (Space n) ι ν Γ
  rw [← hp.map_eq, Measure.map_map (by fun_prop) hp.measurable]
  exact Measure.pi_map_pi (μ := fun i => (ν i).prod (Γ i))
    (f := fun _ y => y.1 + y.2) (fun _ => by fun_prop)

/-- The comparison law is the product of the original marginals with the
same independent noises. Appending this common noise factor costs zero
relative entropy, and applying addition gives the data processing bound. -/
theorem totalCorrelation_add_independent_le (μ : Measure (ι → Space n))
    [IsProbabilityMeasure μ] (Γ : ι → Measure (Space n)) [∀ i, IsProbabilityMeasure (Γ i)] :
    ScalarIC.totalCorrelation ((μ.prod (Measure.pi Γ)).map (fun y => y.1 + y.2)) ≤
      ScalarIC.totalCorrelation μ := by
  let ν := fun i => μ.map (Function.eval i)
  have hp (i : ι) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have hd := klDiv_map_le (μ.prod (Measure.pi Γ)) ((Measure.pi ν).prod (Measure.pi Γ))
    (show Measurable (fun y : (ι → Space n) × (ι → Space n) => y.1 + y.2) by fun_prop)
  have hk := klDiv_compProd_left μ (Measure.pi ν) (Kernel.const (ι → Space n) (Measure.pi Γ))
  rw [Measure.compProd_const, Measure.compProd_const] at hk
  rw [hk, pi_map_add ν Γ] at hd
  simp only [ScalarIC.totalCorrelation, map_add_eval]
  exact hd

/-- One fresh, independently sampled standard Gaussian block per coordinate. -/
def noised (μ : Measure (ι → Space n)) : Measure (ι → Space n) :=
  (μ.prod (Measure.pi (fun _ : ι => stdGaussian (Space n)))).map (fun y => y.1 + y.2)

instance (μ : Measure (ι → Space n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (noised μ) := by
  unfold noised
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem noised_eval (μ : Measure (ι → Space n)) (i : ι) :
    (noised μ).map (Function.eval i) =
      ((μ.map (Function.eval i)).prod (stdGaussian (Space n))).map (fun y => y.1 + y.2) :=
  map_add_eval μ (fun _ => stdGaussian (Space n)) i

theorem totalCorrelation_noised_le (μ : Measure (ι → Space n)) [IsProbabilityMeasure μ] :
    ScalarIC.totalCorrelation (noised μ) ≤ ScalarIC.totalCorrelation μ :=
  totalCorrelation_add_independent_le μ (fun _ => stdGaussian (Space n))

end Networks.Heat.Split
