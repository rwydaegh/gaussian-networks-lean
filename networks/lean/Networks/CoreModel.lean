import Letters.OperationalFano

/-!
A finite scalar interference channel with rational coefficients. Each sender
has one intended receiver. Rates are in nats per use. The operational region
uses independent uniform messages and a separate energy ceiling on each word.
The dependence estimate uses arbitrary joint labels and expected energies.
-/

noncomputable section

namespace Networks

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
  InformationTheory Filter
open scoped ENNReal Topology

/-- Row i contains the gains into receiver i. Noise variance is one. -/
structure ScalarIC (ι : Type) where
  gain : ι → ι → ℚ
  power : ι → ℚ
  power_nonneg : ∀ i, 0 ≤ power i

namespace ScalarIC

variable {ι : Type} {n : ℕ}

def unit (gain : ι → ι → ℚ) : ScalarIC ι where
  gain := gain
  power := fun _ => 1
  power_nonneg := fun _ => zero_le_one

variable [Fintype ι] (H : ScalarIC ι)

/-- The same gain matrix acts separately at each time in the word. -/
def signal (x : ι → Space n) (i : ι) : Space n :=
  ∑ j, (H.gain i j : ℝ) • x j

section Labels

variable {L : ι → Type} [∀ i, MeasurableSpace (L i)]
  (μ : Measure ((i : ι) → L i)) (X : (i : ι) → L i → Space n)

/-- Relative entropy of the joint label law to the product of its marginals.
This quantity can be infinite. -/
def totalCorrelation : ℝ≥0∞ :=
  klDiv μ (Measure.pi fun i => μ.map (Function.eval i))

/-- The marginal experiment for a single receiver. Each waveform depends
only on the corresponding label. -/
def labelOutput (i : ι) : Measure (L i × Space n) :=
  (μ.prod (stdGaussian (Space n))).map fun w =>
    (w.1 i, H.signal (fun j => X j (w.1 j)) i + w.2)

/-- Information about the intended label, in nats for the whole word. -/
def info (i : ι) : ℝ≥0∞ :=
  let J := H.labelOutput μ X i
  klDiv J (J.fst.prod J.snd)

def average : Prop :=
  ∀ i, Integrable (fun w => ‖X i (w i)‖ ^ 2) μ ∧
    (∫ w, ‖X i (w i)‖ ^ 2 ∂μ) ≤ n * (H.power i : ℝ)

theorem totalCorrelation_pi (ν : (i : ι) → Measure (L i)) [∀ i, IsProbabilityMeasure (ν i)] :
    totalCorrelation (Measure.pi ν) = 0 := by
  have hm (i : ι) := (measurePreserving_eval ν i).map_eq
  simp only [totalCorrelation, hm, klDiv_self]

end Labels

/-- A fixed finite price K bounds the gain from dependent labels, uniformly
in the word length. Independent private seeds may be part of the labels. -/
def DependencePrice (C K : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ K ∧
  ∀ {n : ℕ}, 0 < n → ∀ {L : ι → Type} [∀ i, MeasurableSpace (L i)]
    [∀ i, StandardBorelSpace (L i)] (μ : Measure ((i : ι) → L i)) [IsProbabilityMeasure μ]
    (X : (i : ι) → L i → Space n), (∀ i, Measurable (X i)) → H.average μ X →
    ∑ i, H.info μ X i ≤ ENNReal.ofReal (n * C) + ENNReal.ofReal K * totalCorrelation μ

variable {H} {C K : ℝ}

/-- The real version applies whenever the labels have finite total correlation.
Finiteness of every information term follows from the estimate. -/
theorem DependencePrice.real (h : H.DependencePrice C K) (hn : 0 < n)
    {L : ι → Type} [∀ i, MeasurableSpace (L i)] [∀ i, StandardBorelSpace (L i)]
    (μ : Measure ((i : ι) → L i)) [IsProbabilityMeasure μ]
    (X : (i : ι) → L i → Space n) (hX : ∀ i, Measurable (X i))
    (hP : H.average μ X) (ht : totalCorrelation μ ≠ ∞) :
    ∑ i, (H.info μ X i).toReal ≤ n * C + K * (totalCorrelation μ).toReal := by
  have hb := h.2.2 hn μ X hX hP
  have hm := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K)) ht
  have hf : ENNReal.ofReal (n * C) + ENNReal.ofReal K * totalCorrelation μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hm⟩
  have hi (i : ι) (_ : i ∈ Finset.univ) : H.info μ X i ≠ ∞ :=
    ne_top_of_le_ne_top hf ((Finset.single_le_sum (f := H.info μ X)
      (fun _ _ => bot_le) (Finset.mem_univ i)).trans hb)
  have he := ENNReal.toReal_mono hf hb
  rwa [ENNReal.toReal_sum hi, ENNReal.toReal_add ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) h.1),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal h.2.1] at he

section Independent

variable (H) (u : ι → User n)

abbrev Messages := (i : ι) → (u i).M
abbrev Sample := Messages u × (ι → Space n)

def messages : Measure (Messages u) := Measure.pi fun i => Fano.uniform (u i).M

instance messages_probability : IsProbabilityMeasure (messages u) := by
  unfold messages
  infer_instance

/-- All senders are independent, and each receiver has fresh white noise. -/
def law : Measure (Sample u) :=
  (messages u).prod (Measure.pi fun _ : ι => stdGaussian (Space n))

instance law_probability : IsProbabilityMeasure (law u) := by
  unfold law
  infer_instance

def received (i : ι) (w : Sample u) : Space n :=
  H.signal (fun j => (u j).X (w.1 j)) i + w.2 i

/-- Average probability that at least one receiver fails. -/
def jointError : ℝ := (law u).real {w | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i}

/-- A common block length must work for all rates and all receivers. -/
def region : Set (ι → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ u : ι → User n,
      (∀ i, (u i).energy (H.power i : ℝ)) ∧ (∀ i, R i - ε ≤ (u i).rate) ∧
        H.jointError u ≤ ε}

def sumCapacity : ℝ := sSup ((fun R : ι → ℝ => ∑ i, R i) '' H.region)

theorem zero_mem : (0 : ι → ℝ) ∈ H.region := by
  refine ⟨fun _ => le_rfl, fun ε hε N => ⟨N+1, Nat.succ_pos _, Nat.le_succ _,
    fun _ => silence _, ?_, ?_, ?_⟩⟩
  · intro i j
    change ‖(0 : Space (N+1))‖ ^ 2 ≤ _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast H.power_nonneg i)
  · intro i
    exact (sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)
  · let u : ι → User (N+1) := fun _ => silence (N+1)
    have h : {w : Sample u | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i} = ∅ := by
      exact Set.eq_empty_of_forall_notMem (fun w ⟨i, hi⟩ => hi (Unit.ext _ _))
    change H.jointError u ≤ ε
    rw [jointError, h, measureReal_empty]
    exact hε.le

/-- Each marginal is the single-noise experiment used in the dependence bound. -/
theorem output_eq (i : ι) :
    (law u).map (fun w => (w.1 i, H.received u i w)) =
      H.labelOutput (messages u) (fun j => (u j).X) i := by
  let f := fun w : Sample u => (w.1, w.2 i)
  have hp : MeasurePreserving f (law u) ((messages u).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval _ i)
  let g := fun w : Messages u × Space n =>
    (w.1 i, H.signal (fun j => (u j).X (w.1 j)) i + w.2)
  have hs : Measurable (fun m : Messages u => H.signal (fun j => (u j).X (m j)) i) := by
    classical
    exact measurable_of_finite _
  have hg : Measurable g :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((hs.comp measurable_fst).add measurable_snd)
  change (law u).map (g ∘ f) = _
  rw [← Measure.map_map hg hp.measurable, hp.map_eq]
  rfl

theorem measurable_received (i : ι) : Measurable (H.received u i) := by
  classical
  have hs : Measurable (fun m : Messages u => H.signal (fun j => (u j).X (m j)) i) :=
    measurable_of_finite _
  exact (hs.comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)

/-- A finite-code Fano bound for the actual joint error, in nats. -/
theorem fano (i : ι) :
    (1 - H.jointError u) * Real.log (Fintype.card (u i).M) - Real.log 2 ≤
      (H.info (messages u) (fun j => (u j).X) i).toReal := by
  let f := fun w : Sample u => (w.1 i, H.received u i w)
  have hm : Measurable f :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk (H.measurable_received u i)
  let J := (law u).map f
  have : IsProbabilityMeasure J := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hfst : J.fst = Fano.uniform (u i).M := by
    unfold J
    rw [Measure.fst, Measure.map_map measurable_fst hm]
    change (law u).map (Function.eval i ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst,
      show (law u).map Prod.fst = messages u from measurePreserving_fst.map_eq]
    exact (measurePreserving_eval _ i).map_eq
  have he : J.real (u i).correctᶜ ≤ H.jointError u := by
    rw [show J = (law u).map f from rfl, map_measureReal_apply hm (u i).correct_measurable.compl]
    exact measureReal_mono (fun w hw => ⟨i, hw⟩)
  rw [measureReal_compl (u i).correct_measurable, probReal_univ] at he
  have hf := Fano.fano_lower_log_two J (u i).correct_measurable (u i).correct_unique
  have hl : 0 ≤ Real.log (Fintype.card (u i).M) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := (u i).M))
  unfold info
  rw [← H.output_eq u i]
  change _ ≤ (klDiv J (J.fst.prod J.snd)).toReal
  rw [hfst]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right
    (show 1 - H.jointError u ≤ J.real (u i).correct by linarith only [he]) hl) le_rfl).trans hf

theorem average_of_energy (hu : ∀ i, (u i).energy (H.power i : ℝ)) :
    H.average (messages u) (fun j => (u j).X) := by
  classical
  intro i
  have he : Integrable (fun w : Messages u => ‖(u i).X (w i)‖ ^ 2) (messages u) :=
    Integrable.of_finite
  refine ⟨he, ?_⟩
  have hb := integral_mono he (integrable_const ((n : ℝ) * (H.power i : ℝ)))
    (fun w => hu i (w i))
  rwa [integral_const, probReal_univ, one_smul] at hb

/-- At independent code inputs the dependence cost is exactly zero. -/
theorem sum_info_le (h : H.DependencePrice C K) (hn : 0 < n)
    (hu : ∀ i, (u i).energy (H.power i : ℝ)) :
    ∑ i, (H.info (messages u) (fun j => (u j).X) i).toReal ≤ n * C := by
  have ht : totalCorrelation (messages u) = 0 := totalCorrelation_pi _
  have hb := h.real hn (messages u) (fun j => (u j).X) (fun _ => measurable_of_finite _)
    (H.average_of_energy u hu) (by rw [ht]; exact ENNReal.zero_ne_top)
  simpa only [ht, ENNReal.toReal_zero, mul_zero, add_zero] using hb

private theorem discounted (i : ι) {ε r : ℝ} (hε : ε ≤ 1)
    (he : H.jointError u ≤ ε) (hr : r - ε ≤ (u i).rate) (hl : 1 / (n : ℝ) ≤ ε) :
    (r - ε) * (1 - ε) - ε ≤
      (H.info (messages u) (fun j => (u j).X) i).toReal / n := by
  have hl₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl' : Real.log 2 / n ≤ ε :=
    (div_le_div_of_nonneg_right hl₂ (Nat.cast_nonneg _)).trans hl
  refine (sub_le_sub (mul_le_mul hr (sub_le_sub_left he 1)
    (sub_nonneg.mpr hε) (u i).rate_nonneg) hl').trans ?_
  rw [User.rate, div_mul_eq_mul_div, mul_comm (Real.log _), ← sub_div]
  exact div_le_div_of_nonneg_right (H.fano u i) (Nat.cast_nonneg _)

/-- The converse uses the actual probability of joint decoding failure at
each block length. There is no upper bound on the message alphabet sizes. -/
theorem sum_rate_le (h : H.DependencePrice C K) {R : ι → ℝ} (hR : R ∈ H.region) :
    ∑ i, R i ≤ C := by
  let f := fun ε : ℝ => ∑ i, ((R i - ε) * (1 - ε) - ε)
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, R i)) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
  obtain ⟨m, hm, hNm, c, hp, hr, he⟩ := hR.2 ε hε (N + 1)
  have hl : 1 / (m : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ m by exact_mod_cast hNm)).trans hN.le
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => H.discounted c i (le_of_lt hε') he (hr i) hl)).trans ?_
  rw [← Finset.sum_div]
  exact (div_le_iff₀' (by positivity : 0 < (m : ℝ))).mpr (H.sum_info_le c h hm hp)

theorem sumCapacity_le_of_price (h : H.DependencePrice C K) : H.sumCapacity ≤ C := by
  refine csSup_le (Set.Nonempty.image _ ⟨_, H.zero_mem⟩) ?_
  rintro _ ⟨R, hR, rfl⟩
  exact H.sum_rate_le h hR

/-- A simultaneous achievable vector and a matching dependence estimate
identify the ordinary independent-message sum capacity. -/
theorem sumCapacity_eq_of_price {R : ι → ℝ} (hR : R ∈ H.region)
    (h : H.DependencePrice (∑ i, R i) K) : H.sumCapacity = ∑ i, R i := by
  refine le_antisymm (H.sumCapacity_le_of_price h) (le_csSup ?_ ⟨R, hR, rfl⟩)
  refine ⟨∑ i, R i, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  exact H.sum_rate_le h hS

end Independent
end ScalarIC
end Networks
