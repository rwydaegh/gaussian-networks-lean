import Networks.Topology
import Letters.GaussianInputs

/-! The independent noises and the unclipped Gaussian law of a relay bank. -/

noncomputable section

namespace Networks.Gap

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Channel.GaussianInputs
open scoped Classical

variable {m n : ℕ}

/-- A bank relay forwards half its observation, with the usual peak word repair. -/
def bankForward (y : Space n) : Space n :=
  Parity.clip ((1 / 2 : ℝ) • y)

theorem bankForward_peak (y : Space n) : ‖bankForward y‖ ^ 2 ≤ (n : ℝ) :=
  Parity.clip_energy _

theorem bankForward_measurable : Measurable (bankForward (n := n)) :=
  Parity.clip_measurable.comp (show Measurable (fun y : Space n => (1 / 2 : ℝ) • y) by
    fun_prop)

abbrev BankNoise (m n : ℕ) := (Fin m → Space n) × Space n

/-- Independent observations at the bank and fresh noise downstream. -/
def bankNoiseLaw (m n : ℕ) : Measure (BankNoise m n) :=
  (Measure.pi (fun _ : Fin m => stdGaussian (Space n))).prod (stdGaussian (Space n))

instance bankNoiseLaw_probability : IsProbabilityMeasure (bankNoiseLaw m n) := by
  unfold bankNoiseLaw
  infer_instance

/-- The receiving relay (or destination) adds the transmitted bank words. -/
def bankReceive (x : Space n) (w : BankNoise m n) : Space n :=
  (∑ a, bankForward (x + w.1 a)) + w.2

theorem measurable_bankReceive {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → Space n} {w : Ω → BankNoise m n}
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun z => bankReceive (x z) (w z)) := by
  unfold bankReceive
  apply Measurable.add _ (measurable_snd.comp hw)
  exact Finset.measurable_sum _ fun a _ =>
    bankForward_measurable.comp (hx.add (((measurable_pi_apply a).comp measurable_fst).comp hw))

/-- Fresh receiver noise plus the amplified bank noise, before normalization. -/
def bankIdealNoise (w : BankNoise m n) : Space n :=
  w.2 + (1 / 2 : ℝ) • ∑ a, w.1 a

private theorem bankSumLaw :
    MeasurePreserving (fun w : Fin m → Space n => ∑ a, w a)
      (Measure.pi (fun _ : Fin m => stdGaussian (Space n))) (normal n m) := by
  refine ⟨Finset.measurable_sum _ (fun a _ => measurable_pi_apply a), Measure.ext_of_charFun ?_⟩
  rw [charFun_map_sum_pi_eq_prod]
  funext t
  simp only [Finset.prod_apply, charFun_stdGaussian, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_nat_mul, charFun_normal (Nat.cast_nonneg m),
    Complex.ofReal_natCast]
  congr 1
  ring

private theorem normal_one : normal n 1 = stdGaussian (Space n) := by
  simp [normal]

/-- Every coordinate of the ideal noise has variance 1 + m/4, with independent
coordinates. The right-hand measure is this scalar variance times the identity. -/
theorem bankIdealNoise_law :
    MeasurePreserving (bankIdealNoise (m := m) (n := n)) (bankNoiseLaw m n)
      (normal n (1 + (m : ℝ) / 4)) := by
  have hp := bankSumLaw (m := m) (n := n)
  have he : (1 : ℝ) + (1 / 2) ^ 2 * m = 1 + (m : ℝ) / 4 := by ring
  have hm := mix_law (n := n) (p := 1) (q := (m : ℝ)) (1 / 2) zero_le_one
    (Nat.cast_nonneg m)
  rw [normal_one, he] at hm
  exact hm.comp (Measure.measurePreserving_swap.comp
    (hp.prod (MeasurePreserving.id (stdGaussian (Space n)))))

/-- The inverse standard deviation of the ideal receiver noise. -/
def bankNormalize (m : ℕ) : ℝ := (Real.sqrt (1 + (m : ℝ) / 4))⁻¹

/-- The signal gain after normalization to standard Gaussian noise. -/
def bankEffectiveGain (m : ℕ) : ℝ := bankNormalize m * ((m : ℝ) / 2)

private theorem normalize_var (m : ℕ) :
    bankNormalize m ^ 2 * (1 + (m : ℝ) / 4) = 1 := by
  have h : 0 < 1 + (m : ℝ) / 4 := by positivity
  rw [bankNormalize, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem bankEffectiveGain_sq (m : ℕ) : bankEffectiveGain m ^ 2 = (m : ℝ)^2 / (m + 4) := by
  have h : 0 < 1 + (m : ℝ) / 4 := by positivity
  rw [bankEffectiveGain, bankNormalize, mul_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp
  ring

/-- Scaling the ideal noise by its inverse standard deviation gives white unit
noise, on the very same sample space as the clipped relay. -/
theorem bankNormalizeNoise_law :
    MeasurePreserving (fun w : BankNoise m n => bankNormalize m • bankIdealNoise w)
      (bankNoiseLaw m n) (stdGaussian (Space n)) := by
  have h := scale (n := n) (bankNormalize m) (p := 1 + (m : ℝ) / 4) (by positivity)
  rw [normalize_var, normal_one] at h
  exact h.comp bankIdealNoise_law

end Networks.Gap
