import Networks.HeatReplaceMarginals
import Networks.HeatReplaceResampleKernel
import Networks.HeatReplaceFirstRest

/-! Marginal identities for an extension of the first transport law. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory Matrix Letters.Channel Heat HeatFlow LupinDiscrete Heat.Resample
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {J : Type} {n : ℕ}

local notation "E" => Space n

/-- An atom and the first, unmodified Gaussian have product law. -/
theorem wordNoiseLaw_atom_fst (p : Ω → ℝ) (rest : Ω → J) (ν : J → Measure (E × E))
    {Γ : Measure E} [IsProbabilityMeasure Γ] (hν : ∀ j, (ν j).map Prod.fst = Γ) :
    (wordNoiseLaw p rest ν).map (fun z => (z.1,z.2.1)) = (law p).prod Γ := by
  let f : Ω × (E × E) → Ω × E := fun z => (z.1,z.2.1)
  have hf : Measurable f := by unfold f; fun_prop
  have he := Split.finite_prod_image p Γ (measurable_id : Measurable (id : Ω × E → Ω × E))
  rw [Measure.map_id] at he
  rw [he, wordNoiseLaw, finiteKernelLaw, LupinMixture.mix, Measure.map_finset_sum hf.aemeasurable]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_map hf measurable_prodMk_left,
    ← hν (rest ω), Measure.map_map (by fun_prop) measurable_fst]
  rfl

open CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

theorem split_variance_strict (reg : Regime Δ ε l T) {u : ℝ} (hu : 0 ≤ u) :
    4 * (physicalT l / ε) < 1 ∧ 0 < physicalR l + u - physicalT l / ε := by
  have h : physicalT l / ε ≤ ε := by
    rw [div_le_iff₀ reg.eps_pos, ← sq]
    exact reg.t.trans (by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) reg.eps_sq 2)
  constructor <;> linarith only [h,reg.eps_milli,reg.r_lo,hu]


theorem extension_atom_noise (i : V) (ν : X.Rest i → Measure (E × E))
    (η : Measure ((X.Atom × (E × E)) × E))
    (hν : ∀ j, (ν j).map Prod.fst = multivariateGaussian 0 ((physicalT l / ε) • 1))
    (hleft : η.map Prod.fst = wordNoiseLaw X.q (X.rest i) ν) :
    η.map (fun z => (z.1.1,z.1.2.1)) =
      (law X.q).prod (multivariateGaussian 0 ((physicalT l / ε) • 1)) := by
  have h := wordNoiseLaw_atom_fst X.q (X.rest i) ν hν
  rw [← hleft, Measure.map_map (by fun_prop) measurable_fst] at h
  exact h

theorem wordNoiseLaw_atom (i : V) (ν : X.Rest i → Measure (E × E))
    (hν : ∀ j, (ν j).map Prod.fst = multivariateGaussian 0 ((physicalT l / ε) • 1)) :
    (wordNoiseLaw X.q (X.rest i) ν).map Prod.fst = law X.q := by
  have h := wordNoiseLaw_atom_fst X.q (X.rest i) ν hν
  have he := congrArg (fun μ : Measure (X.Atom × E) => μ.map Prod.fst) h
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod,
    measure_univ, one_smul] at he
  exact he

theorem extension_label_noise (i : V) (ν : X.Rest i → Measure (E × E))
    (η : Measure ((X.Atom × (E × E)) × E))
    (hν : ∀ j, (ν j).map Prod.fst = multivariateGaussian 0 ((physicalT l / ε) • 1))
    (hjoint : η.map (fun z => (z.1.1 (i,false), z.2)) =
      ((wordNoiseLaw X.q (X.rest i) ν).map (fun z => z.1 (i,false))).prod
        (multivariateGaussian 0 ((physicalT l / ε) • 1 + physicalT l • X.Z i))) :
    η.map (fun z => (z.1.1 (i,false), z.2)) =
      ((law X.q).map (fun ω => ω (i,false))).prod
        (multivariateGaussian 0 ((physicalT l / ε) • 1 + physicalT l • X.Z i)) := by
  rw [hjoint]
  have hl := wordNoiseLaw_atom X i ν hν
  have he := congrArg (fun μ : Measure X.Atom => μ.map (fun ω => ω (i,false))) hl
  rw [Measure.map_map (measurable_of_finite _) measurable_fst] at he
  rw [← he]
  rfl

end Networks.HeatReplace
