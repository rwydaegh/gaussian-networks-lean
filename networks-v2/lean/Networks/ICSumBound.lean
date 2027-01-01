import Networks.ICSumConverse
import Networks.CoreKL
import Networks.Cell
import Letters.RowCaps

/-!
For an independent-message code, an individual receiver can only lose
information by observing the other senders. Its own direct link therefore
bounds the rate even if the power constraint is imposed only on average.
-/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational Letters.Smoothed Letters.OutputDivergence
  MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

section Noise

variable {Ω A B Z : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independent fresh randomness can be included with the second observation. -/
private theorem independent_fresh (ν : Measure Z) [IsProbabilityMeasure ν]
    {V : Ω → B} {L : Ω → A} (hV : Measurable V) (hL : Measurable L) (hi : IndepFun V L μ) :
    IndepFun (V ∘ Prod.fst) (Prod.map L id) (μ.prod ν) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hV.comp measurable_fst).aemeasurable
    (hL.prodMap measurable_id).aemeasurable).mpr
  have he := Measure.map_prod_map μ ν (hV.prodMk hL) measurable_id
  rw [Measure.map_id, hi.map_prod_eq_prod_map_map hV.aemeasurable hL.aemeasurable] at he
  have hl := Measure.map_prod_map μ ν hL measurable_id
  rw [Measure.map_id] at hl
  rw [← Measure.map_map hV measurable_fst, measurePreserving_fst.map_eq,
    ← hl, ← Measure.prodAssoc_prod, he, Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hV.prodMk hL).prodMap measurable_id)]
  rfl

variable {n : ℕ} {L : Ω → A} {V : Ω → Space n} {x : A → Space n}

/-- Independent interference degrades the direct Gaussian observation. -/
private theorem degrade (hL : Measurable L) (hx : Measurable x) (hV : Measurable V)
    (hi : IndepFun V L μ) :
    ScoreTest.info (μ.prod (stdGaussian (Space n))) (L ∘ Prod.fst)
      (fun w => V w.1 + x (L w.1) + w.2) ≤
    ScoreTest.info (μ.prod (stdGaussian (Space n))) (L ∘ Prod.fst)
      (fun w => x (L w.1) + w.2) := by
  let f := fun p : A × Space n => (p.1, x p.1 + p.2)
  have hf : Measurable f := measurable_fst.prodMk ((hx.comp measurable_fst).add measurable_snd)
  have hind := (independent_fresh (stdGaussian (Space n)) hV hL hi).symm.comp hf measurable_id
  have hd := ScoreTest.info_noise (hL.comp measurable_fst)
    (((hx.comp hL).comp measurable_fst).add measurable_snd) (hV.comp measurable_fst)
    hind (w := fun p : Space n × Space n => p.2 + p.1) (by fun_prop)
  simp only [add_assoc]
  exact hd

private theorem direct_info_bound (hn : 0 < n) (hL : Measurable L)
    {X : Ω → Space n} (hX : Measurable X) (hi : Integrable (fun w => ‖X w‖ ^ 2) μ)
    {P : ℝ} (hp : wordPower μ n X ≤ P) :
    let I := ScoreTest.info (μ.prod (stdGaussian (Space n))) (L ∘ Prod.fst)
      (fun w => X w.1 + w.2)
    I ≠ ∞ ∧ I.toReal ≤ n * (Real.log (1 + P) / 2) := by
  have he : (μ.prod (stdGaussian (Space n))).map (L ∘ Prod.fst) = μ.map L := by
    rw [← Measure.map_map hL measurable_fst, measurePreserving_fst.map_eq]
  have h := labelled_klDiv hL hX hi
  dsimp only [ScoreTest.info]
  rw [he]
  refine ⟨h.1, h.2.le.trans ?_⟩
  have hnoise : noise n ≤ entropyGiven μ L X := noise_le_entropyGiven hL hX hi
  have hpower := wordPower_nonneg (μ := μ) (n := n) (by positivity) X
  refine (sub_le_sub_left hnoise _).trans ?_
  apply (div_le_iff₀' (by positivity : 0 < (n : ℝ))).mp
  exact (gaussianSmoothedGain_le hn hX hi).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right hp _)) (by norm_num))

end Noise

variable {ι : Type} [Fintype ι] (H : ScalarIC ι) {n : ℕ}

/-- The single-user Gaussian ceiling under expected energy. It uses only
the intended gain, even if the other entries of the row are arbitrarily large. -/
theorem info_bound (hn : 0 < n) (u : ι → User n)
    (hp : H.average (messages u) (fun j => (u j).X)) (i : ι) :
    (H.info (messages u) (fun j => (u j).X) i).toReal ≤
      n * (Real.log (1 + (H.gain i i : ℝ)^2 * (H.power i : ℝ)) / 2) := by
  let μ := messages u
  let L : Messages u → (u i).M := Function.eval i
  let V := fun w : Messages u => H.interference (words (fun j => (u j).X) w) i
  let x := fun a => (H.gain i i : ℝ) • (u i).X a
  let Y := fun w : Messages u => H.signal (fun j => (u j).X (w j)) i
  let G := stdGaussian (Space n)
  have hL : Measurable L := measurable_pi_apply i
  have hV : Measurable V := measurable_of_finite _
  have hx : Measurable x := measurable_of_finite _
  have hy : Measurable Y := measurable_of_finite _
  have hind : IndepFun V L μ := by
    have hz : totalCorrelation μ = 0 := totalCorrelation_pi _
    have hb : ScoreTest.info μ L V ≤ totalCorrelation μ :=
      H.interference_info_le μ (X := fun j => (u j).X) (fun _ => measurable_of_finite _) i
    rw [hz] at hb
    exact ((indepFun_iff_map_prod_eq_prod_map_map hL.aemeasurable hV.aemeasurable).mpr
      (klDiv_eq_zero_iff.mp (le_bot_iff.mp hb))).symm
  have he : H.info μ (fun j => (u j).X) i =
      ScoreTest.info (μ.prod G) (L ∘ Prod.fst) (fun w => Y w.1 + w.2) := by
    let f := fun w : Messages u × Space n => (L w.1, Y w.1 + w.2)
    have hm : Measurable f :=
      (hL.comp measurable_fst).prodMk ((hy.comp measurable_fst).add measurable_snd)
    change klDiv ((μ.prod G).map f) (((μ.prod G).map f).fst.prod ((μ.prod G).map f).snd) = _
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
    rfl
  have hY : Y = fun w => V w + x (L w) := by
    funext w
    exact (sub_add_cancel (Y w) (x (L w))).symm
  have hpow : wordPower μ n (x ∘ L) ≤ (H.gain i i : ℝ)^2 * (H.power i : ℝ) := by
    simp only [wordPower, Function.comp_apply, x, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      integral_const_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity : 0 < (n : ℝ))).mpr
      (hp i).2) (sq_nonneg _)
  have hd := direct_info_bound hn hL (hx.comp hL) Integrable.of_finite hpow
  rw [he, hY]
  exact (ENNReal.toReal_mono hd.1 (degrade hL hx hV hind)).trans hd.2

/-- All rational scalar channels satisfy the finite direct-link converse. -/
theorem directBound : H.DirectBound := fun hn u hp i => H.info_bound hn u hp i

end Networks.ScalarIC
