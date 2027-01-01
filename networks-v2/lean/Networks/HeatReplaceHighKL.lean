import Networks.HeatNoise
import Networks.HeatShiftJoint
import Networks.HeatSplitLaw
import Networks.HeatCrossResolvent

/-! Entropy bounds for the faint observation jointly with the replacement label. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix Heat
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

/-- Independent smoothing of the signal preserves the label and costs at most
its marginal reference divergence plus the original signal-label information. -/
theorem klDiv_noisy_label_le {U J : Type*} [MeasurableSpace U] [MeasurableSpace J]
    [StandardBorelSpace J] {n : ℕ} (μ : Measure U) [IsProbabilityMeasure μ]
    (Γ R : Measure (Space n)) [IsProbabilityMeasure Γ] [IsProbabilityMeasure R]
    {a : U → J} {x : U → Space n} (ha : Measurable a) (hx : Measurable x) :
    let P := μ.map a
    let N := μ.map (fun u => (a u, x u))
    klDiv ((μ.prod Γ).map (fun p => (a p.1, x p.1 + p.2))) (P.prod R) ≤
      klDiv (addNoise Γ (μ.map x)) R + klDiv N (P.prod (μ.map x)) := by
  intro P N
  let r : U → Space n × J := fun u => (x u, a u)
  let ν := μ.map r
  let Q := μ.map x
  have hr : Measurable r := hx.prodMk ha
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  have hJ : Nonempty J := nonempty_of_isProbabilityMeasure P
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hN : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff (ha.prodMk hx).aemeasurable).2 inferInstance
  have hνfst : ν.fst = Q := by
    change (μ.map r).map Prod.fst = μ.map x
    rw [Measure.map_map measurable_fst hr]
    rfl
  have hνsnd : ν.snd = P := by
    change (μ.map r).map Prod.snd = μ.map a
    rw [Measure.map_map measurable_snd hr]
    rfl
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance
  have hswap : N.map Prod.swap = ν := by
    change (μ.map _).map Prod.swap = _
    rw [Measure.map_map measurable_swap (ha.prodMk hx)]
    rfl
  have hMI : klDiv ν (Q.prod P) ≤ klDiv N (P.prod Q) := by
    simpa only [hswap, Measure.prod_swap] using klDiv_map_le N (P.prod Q) measurable_swap
  have hprod := Measure.map_prod_map μ Γ hr (measurable_id (α := Space n))
  rw [Measure.map_id] at hprod
  have hS : (smoothFirst Γ ν).map Prod.swap =
      (μ.prod Γ).map (fun p => (a p.1, x p.1 + p.2)) := by
    rw [smoothFirst_eq_map_prod, show ν.prod Γ = _ from hprod, Measure.map_map (by fun_prop)
      (hr.prodMap measurable_id), Measure.map_map measurable_swap (by fun_prop)]
    rfl
  have hb := klDiv_smoothFirst_reference_le Γ R P ν
  rw [hνfst, hνsnd, klDiv_self, add_zero] at hb
  calc
    _ = klDiv ((smoothFirst Γ ν).map Prod.swap) ((R.prod P).map Prod.swap) := by
      rw [hS, Measure.prod_swap]
    _ ≤ klDiv (smoothFirst Γ ν) (R.prod P) := klDiv_map_le _ _ measurable_swap
    _ ≤ _ := hb.trans (add_le_add le_rfl hMI)

end Networks.HeatReplace

namespace Networks.Heat.Experiment

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix HeatReplace HeatFlow
open CoreScore Lupin LupinDiscrete
open scoped Classical ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

/-- Capped covariance for observing the interference at the high-projection power. -/
def highReference (i : V) : Matrix (Fin n) (Fin n) ℝ := 1 + ε ^ 2 • X.Z i

theorem highReference_posDef (i : V) : (X.highReference i).PosDef := by
  unfold highReference
  exact PosDef.one.add_posSemidef ((spectralCap_posSemidef (by norm_num) (X.hH i)).smul (sq_nonneg _))

theorem highReference_upper (i : V) : ((2 : ℝ) • 1 - X.highReference i).PosSemidef := by
  have he : ε ^ 2 * (3 / 20 : ℝ) ≤ 1 := by
    have hs : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ X.reg.eps_pos.le X.reg.eps_one 2).trans_eq (by norm_num)
    nlinarith only [hs]
  have hrem : ((1 - ε ^ 2 * (3 / 20 : ℝ)) • (1 : CovMatrix n)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr he)
  have hcap : ((3 / 20 : ℝ) • (1 : CovMatrix n) - X.Z i).PosSemidef :=
    spectralCap_le_identity _ (X.hH i)
  convert hrem.add (hcap.smul (sq_nonneg ε)) using 1
  simp only [highReference, sub_smul, one_smul, smul_sub, smul_smul, two_smul]
  abel

theorem highReference_norm_le (i : V) : ‖X.highReference i‖ ≤ 2 :=
  cross_opNorm_le_of_psd_le_smul_one (by norm_num) (X.highReference_posDef i).posSemidef
    (Matrix.le_iff.mpr (X.highReference_upper i))

/-- Real weak-observation budget before the additional label information. -/
def highFaintBudget (i : V) : ℝ :=
  ε ^ 2 * (∑ j ∈ neighborhood X.E i,
    (X.d j + X.w j + (ε ^ 2 + physicalXi l) * X.e j)) + X.D i

theorem highFaintBudget_nonneg (i : V) : 0 ≤ X.highFaintBudget i := by
  unfold highFaintBudget
  apply add_nonneg _ (X.D_nonneg i)
  refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
  exact add_nonneg (add_nonneg (X.d_nonneg j) (X.w_nonneg j))
    (mul_nonneg (add_nonneg (sq_nonneg _) X.reg.links.xi_pos.le) (X.e_nonneg j))

/-- Marginal KL for the actual unit-noise observation. -/
theorem highFaint_kl_le (i : V) {C : ℝ} (h : X.Faint C) :
    klDiv (addNoise (stdGaussian (Space n)) ((law X.q).map (fun ω => Real.sqrt (ε ^ 2) • X.L i ω)))
      (multivariateGaussian 0 (X.highReference i)) ≤ ENNReal.ofReal (C * X.highFaintBudget i) := by
  let L := fun ω => Real.sqrt (ε ^ 2) • X.L i ω
  have hs : 0 < ε ^ 2 := sq_pos_of_pos X.reg.eps_pos
  have hv := h i (ε ^ 2) hs (X.reg.eps_sq.trans X.reg.faint_eps)
  let : IsProbabilityMeasure (law X.q) := law_probability X.hq
  let : IsProbabilityMeasure ((law X.q).map L) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite L).aemeasurable).2 inferInstance
  change klDiv (addNoise _ ((law X.q).map L)) _ ≤ _
  rw [addNoise_eq_map_prod, Split.mixture_law X.hq L]
  have hG := mixture_density_klDiv L Matrix.PosDef.one 0 (X.highReference_posDef i) X.hq.1 X.hq.2
  rw [← ENNReal.ofReal_toReal hG.1, hG.2]
  simp only [sub_zero]
  exact ENNReal.ofReal_le_ofReal hv

theorem D_le_highPower_Fstar (i : V) : X.D i ≤ ε ^ 2 * X.Fstar i := by
  have hs : 0 < sigma ε l T ^ 2 := sq_pos_of_pos X.reg.sigma_pos
  calc
    _ ≤ sigma ε l T ^ 2 * X.Fstar i := by
      unfold Fstar
      rw [mul_add, mul_div_cancel₀ _ hs.ne']
      exact le_add_of_nonneg_left (mul_nonneg hs.le (X.F_nonneg i))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ X.reg.sigma_pos.le X.reg.sigma_eps 2) (X.Fstar_nonneg i)

/-- The faint cost is multiplied by the power ratio when recovering the signal. -/
theorem highFaintBudget_scaled (i : V) :
    (physicalT l / ε ^ 2) * X.highFaintBudget i ≤ 3 * (ε ^ 2 * X.Fstar i) := by
  let t := physicalT l
  let v := ε ^ 2
  have hv : 0 < v := sq_pos_of_pos X.reg.eps_pos
  have ht : 0 ≤ t := X.reg.links.t_pos.le
  have ht' : t ≤ v := X.reg.t.trans (by
    calc
      ε ^ 4 = v ^ 2 := by dsimp [v]; ring
      _ ≤ v := by
        have hs : v ≤ 1 := X.reg.eps_sq.trans X.reg.eps_one
        nlinarith only [mul_nonneg hv.le (sub_nonneg.mpr hs)])
  have hratio : t / v ≤ 1 := (div_le_one hv).2 ht'
  have hD := (mul_le_of_le_one_left (X.D_nonneg i) hratio).trans (X.D_le_highPower_Fstar i)
  have hsum : t * (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (v + physicalXi l) * X.e j)) ≤
      (2 * v) * X.B₀ i := by
    unfold B₀
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h₁ := mul_le_mul_of_nonneg_right (show t ≤ 2 * v by linarith only [ht', hv])
      (add_nonneg (X.d_nonneg j) (X.w_nonneg j))
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show v + physicalXi l ≤ 2 * v by linarith only [X.reg.xi]) (X.e_nonneg j)) ht
    change t * (X.d j + X.w j + (v + physicalXi l) * X.e j) ≤
      (2 * v) * (X.d j + t * X.e j + X.w j)
    linarith only [h₁, h₂]
  have hmul := mul_le_mul_of_nonneg_left ((X.B₀_le_F i).trans (X.F_le_Fstar i))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  change t / v * (v * (∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (v + physicalXi l) * X.e j)) + X.D i) ≤ _
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hv.ne']
  linarith only [hsum, hmul, hD]

end Networks.Heat.Experiment

namespace Networks.Heat.Experiment

open MeasureTheory ProbabilityTheory InformationTheory Letters.Channel Matrix HeatReplace HeatFlow
open CoreScore Lupin LupinDiscrete
open scoped Classical ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
variable (X : Experiment V n Δ ε l T)

include X

/-- The extra observation power is much larger than the channel's weak
interference power. -/
theorem t_over_highPower_le : physicalT l / ε ^ 2 ≤ ε ^ 2 := by
  apply (div_le_iff₀ (sq_pos_of_pos X.reg.eps_pos)).2
  exact X.reg.t.trans_eq (by ring)

theorem high_noise_share_le : physicalT l / ε ≤ ε ^ 2 := by
  apply (div_le_iff₀ X.reg.eps_pos).2
  exact X.reg.t.trans (by
    calc
      ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
      _ ≤ ε ^ 2 * ε := mul_le_mul_of_nonneg_left X.reg.eps_sq (sq_nonneg _))

/-- The joint cost adds only the information carried by the label. -/
theorem highFaint_label_kl_le (i : V) {C : ℝ} (hC : 0 ≤ C) (h : X.Faint C)
    {U J : Type*} [MeasurableSpace U] [MeasurableSpace J] [StandardBorelSpace J]
    (μ : Measure U) [IsProbabilityMeasure μ] {a : U → J} {L : U → Space n}
    (ha : Measurable a) (hL : Measurable L) (hmap : μ.map L = (law X.q).map (X.L i))
    (hinfo : klDiv (μ.map (fun ω => (a ω, L ω))) ((μ.map a).prod (μ.map L)) ≤
      ENNReal.ofReal (X.D i)) :
    klDiv ((μ.prod (stdGaussian (Space n))).map (fun p => (a p.1, Real.sqrt (ε ^ 2) • L p.1 + p.2)))
      ((μ.map a).prod (multivariateGaussian 0 (X.highReference i))) ≤
      ENNReal.ofReal (C * X.highFaintBudget i + X.D i) := by
  let s := fun x : Space n => Real.sqrt (ε ^ 2) • x
  have hs : Measurable s := by unfold s; fun_prop
  have hm : μ.map (s ∘ L) = (law X.q).map (fun ω => Real.sqrt (ε ^ 2) • X.L i ω) := by
    rw [← Measure.map_map hs hL, hmap,
      Measure.map_map hs (measurable_of_finite (X.L i))]
    rfl
  have hi := klDiv_map_le (μ.map (fun ω => (a ω, L ω)))
    ((μ.map a).prod (μ.map L)) (measurable_id.prodMap hs)
  rw [Measure.map_map (measurable_id.prodMap hs) (ha.prodMk hL), ← Measure.map_prod_map _ _ measurable_id hs,
    Measure.map_id, Measure.map_map hs hL] at hi
  have hj := klDiv_noisy_label_le μ (stdGaussian (Space n))
    (multivariateGaussian 0 (X.highReference i)) ha (hs.comp hL)
  dsimp only at hj
  rw [hm] at hj
  refine hj.trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hC (X.highFaintBudget_nonneg i)) (X.D_nonneg i)]
  refine add_le_add (X.highFaint_kl_le i h) ?_
  rw [hm] at hi
  exact hi.trans hinfo

/-- Its contribution to projected signal energy after undoing the extra power. -/
theorem highFaint_labelBudget_scaled (i : V) {C : ℝ} (hC : 0 ≤ C) :
    (physicalT l / ε ^ 2) * (C * X.highFaintBudget i + X.D i) ≤ (3 * C + 1) * (ε ^ 2 * X.Fstar i) := by
  have hratio : physicalT l / ε ^ 2 ≤ 1 := X.t_over_highPower_le.trans (X.reg.eps_sq.trans X.reg.eps_one)
  have hD := (mul_le_of_le_one_left (X.D_nonneg i) hratio).trans (X.D_le_highPower_Fstar i)
  have hB := mul_le_mul_of_nonneg_left (X.highFaintBudget_scaled i) hC
  linarith only [hB, hD]

end Networks.Heat.Experiment
