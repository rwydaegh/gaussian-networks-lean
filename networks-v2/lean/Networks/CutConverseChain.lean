import Networks.RelayFresh

noncomputable section

namespace Networks.CutConverse

open Letters.ScoreTest MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω M P X R Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace P]
  [Nonempty P] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace R] [Nonempty R]
  [StandardBorelSpace Y] [Nonempty Y]

/-- The receiving side's input is determined by its past. A fresh channel use
can give the receiving side at most the conditional information of the cut inputs. -/
theorem one_use {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Ω → M} {p : Ω → P}
    {x : Ω → X} {r : Ω → R} {z : Ω → Z} {y : Ω → Y} {f : (R × X) × Z → Y}
    (hm : Measurable m) (hp : Measurable p) (hx : Measurable x) (hr : Measurable r)
    (hz : Measurable z) (hf : Measurable f) (hy : ∀ w, y w = f ((r w, x w), z w))
    (hR : ∃ g : P → R, Measurable g ∧ r = g ∘ p)
    (hi : IndepFun (fun w => ((p w, m w), (r w, x w))) z μ)
    (hfin : info μ r y ≠ ∞) : conditionalInfo μ m y p ≤ conditionalInfo μ x y r := by
  have hy_meas : Measurable y := funext hy ▸ hf.comp ((hr.prodMk hx).prodMk hz)
  have hpm := hp.prodMk hm
  have hrx := hr.prodMk hx
  have hall := hpm.prodMk hrx
  have hfresh := Networks.info_noise_fresh hpm hrx hz hf hi
  rw [← funext hy] at hfresh
  have hcut : info μ y (fun w => (p w, m w)) ≤ info μ y (fun w => (r w, x w)) := by
    calc
      info μ y (fun w => (p w, m w)) ≤
          info μ y (fun w => ((p w, m w), (r w, x w))) :=
        Accounting.KL.info_map_le μ hy_meas hall measurable_fst
      _ = info μ y (fun w => (r w, x w)) := by
        rw [info_comm hy_meas hall, hfresh, info_comm hrx hy_meas]
  obtain ⟨g, hg, hgr⟩ := hR
  have hprior : info μ y r ≤ info μ y p := hgr ▸ Accounting.KL.info_map_le μ hy_meas hp hg
  have hfin' : info μ y r ≠ ∞ := by rwa [info_comm hy_meas hr]
  rw [info_chain hy_meas hm hp, info_chain hy_meas hx hr] at hcut
  rw [conditionalInfo_comm hm hy_meas hp, conditionalInfo_comm hx hy_meas hr]
  exact (ENNReal.add_le_add_iff_left hfin').mp ((add_le_add hprior le_rfl).trans hcut)

end Networks.CutConverse
