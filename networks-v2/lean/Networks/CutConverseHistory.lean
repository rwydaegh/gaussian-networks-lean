import Networks.AccountingCut
import Networks.CutConverseTime

/-! Chain rule for the observations before a uniformly sampled use. -/

noncomputable section

namespace Networks.CutConverse

open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {n : ℕ} {Ω M E : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  [MeasurableSpace E] [Zero E] {y : Fin n → Ω → E}

/-- Pad the unobserved coordinates with zeros so every history has the same type. -/
def past (y : Fin n → Ω → E) (t : Fin n) (w : Ω) (s : Fin n) : E :=
  if s < t then y s w else 0

theorem measurable_past (hy : ∀ t, Measurable (y t)) (t : Fin n) : Measurable (past y t) := by
  apply Measurable.of_eval
  intro s
  by_cases h : s < t
  · simpa only [past, ite_eq_left h] using hy s
  · simp only [past, ite_eq_right h]
    exact measurable_const

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {m : Ω → M}

/-- Telescope before cancelling, so no subtraction of extended reals is needed. -/
private theorem history_sum (hm : Measurable m) (hy : ∀ t, Measurable (y t)) :
    (∑ t, info μ m (past y t)) + info μ m (fun w t => y t w) ≤
      ∑ t, info μ m (fun w => (past y t w, y t w)) := by
  let p : ℕ → Ω → Fin n → E := fun k w s => if s.val < k then y s w else 0
  let I := fun k => info μ m (p k)
  have hzero : I 0 = 0 := by
    have h : p 0 = fun _ => (0 : Fin n → E) := by funext w s; simp [p]
    have hi := (indepFun_const_right (μ := μ) m (0 : Fin n → E)).map_prod_eq_prod_map_map
      hm.aemeasurable aemeasurable_const
    unfold I info
    rw [h, hi, klDiv_self]
  have hfull : p n = fun w t => y t w := by
    funext w t
    exact ite_eq_left t.isLt
  have htel : (∑ t : Fin n, I t.val) + I n = ∑ t : Fin n, I (t.val + 1) := by
    rw [Fin.sum_univ_eq_sum_range I, Fin.sum_univ_eq_sum_range (fun k => I (k + 1)),
      ← Finset.sum_range_succ, Finset.sum_range_succ', hzero, add_zero]
  rw [← hfull]
  refine htel.le.trans (Finset.sum_le_sum fun t _ => ?_)
  let f : (Fin n → E) × E → Fin n → E := fun z s => if s = t then z.2 else z.1 s
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro s
    by_cases h : s = t <;> simp only [f, h, ↓reduceIte] <;> fun_prop
  have he : p (t.val + 1) = f ∘ (fun w => (past y t w, y t w)) := by
    funext w s
    by_cases h : s = t
    · subst s
      simp [p, f]
    · have hlt : s.val < t.val + 1 ↔ s < t := by omega
      simp only [p, Function.comp_apply, f, ite_eq_right h, past, hlt]
  unfold I
  rw [he]
  exact Accounting.KL.info_map_le μ hm ((measurable_past hy t).prodMk (hy t)) hf

variable [Fintype M] [Nonempty M] [MeasurableSingletonClass M]

private theorem uniform_finite {P : Type} [MeasurableSpace P] {p : Ω → P}
    (hm : Measurable m) (hl : μ.map m = Letters.Fano.uniform M) (hp : Measurable p) :
    info μ m p ≠ ∞ := by
  have : IsProbabilityMeasure (μ.map fun w => (m w, p w)) :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hp).aemeasurable).mpr inferInstance
  have h := Letters.Fano.fano_ne_top (μ.map fun w => (m w, p w))
  rw [Letters.Fano.reference, Measure.snd_map_prodMk hm hp] at h
  rwa [info, hl]

variable [NeZero n] [StandardBorelSpace E]

theorem info_history (hm : Measurable m) (hl : μ.map m = Letters.Fano.uniform M)
    (hy : ∀ t, Measurable (y t)) :
    (n : ℝ≥0∞)⁻¹ * info μ m (fun w t => y t w) ≤
      conditionalInfo ((Letters.Fano.uniform (Fin n)).prod μ) (fun w => m w.2)
        (fun w => y w.1 w.2) (fun w => (w.1, past y w.1 w.2)) := by
  let ν := (Letters.Fano.uniform (Fin n)).prod μ
  let u := fun w : Fin n × Ω => m w.2
  let c := fun w : Fin n × Ω => (w.1, past y w.1 w.2)
  let v := fun w : Fin n × Ω => y w.1 w.2
  have hu : Measurable u := hm.comp measurable_snd
  have hc : Measurable c := measurable_fst.prodMk
    (measurable_from_prod_countable_right (fun t => measurable_past hy t))
  have hv : Measurable v := measurable_from_prod_countable_right hy
  have hul : ν.map u = Letters.Fano.uniform M := by
    change ν.map (m ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd, measurePreserving_snd.map_eq, hl]
  have hfin := uniform_finite hu hul hc
  change _ ≤ conditionalInfo ν u v c
  apply (WithTop.add_le_add_iff_left (α := ℝ≥0) hfin).mp
  change info ν u c + (n : ℝ≥0∞)⁻¹ * info μ m (fun w t => y t w) ≤
    info ν u c + conditionalInfo ν u v c
  rw [← info_chain hu hv hc]
  let g : (Fin n × (Fin n → E)) × E → Fin n × ((Fin n → E) × E) :=
    fun z => (z.1.1, z.1.2, z.2)
  have hg : Measurable g := by unfold g; fun_prop
  refine le_trans ?_ (Accounting.KL.info_map_le ν hu (hc.prodMk hv) hg)
  have hp := info_time (μ := μ) hm (measurable_past hy)
  have hj := info_time (μ := μ) (p := fun t w => (past y t w, y t w)) hm
    (fun t => (measurable_past hy t).prodMk (hy t))
  change info ν u c = _ at hp
  change info ν u (g ∘ (fun w => (c w, v w))) = _ at hj
  rw [hp, hj, ← mul_add]
  exact mul_le_mul_of_nonneg_left (history_sum hm hy) zero_le

end Networks.CutConverse
