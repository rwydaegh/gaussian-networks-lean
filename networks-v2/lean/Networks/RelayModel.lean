import Letters.OperationalFano

/-!
A finite acyclic scalar Gaussian network with a single message.
Each relay receives one scalar sum and independent standard noise per use.
Only its own strictly earlier observations are available for transmission.
The sink has one noisy scalar observation per use. Rates are in nats.
-/

noncomputable section

namespace Networks

open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Topology ENNReal

/-- Each row gives the gains into a relay. There is one source and one sink,
separate from the relay set. All paths from the source go through relays. -/
structure RelayChannel (ι : Type) [Fintype ι] where
  source : ι → ℚ
  gain : ι → ι → ℚ
  sink : ι → ℚ
  level : ι → ℕ
  acyclic : ∀ i j, gain i j ≠ 0 → level j < level i

/-- The block map at a relay is Borel measurable. Strict causality is a
pointwise condition, including on histories reached after decoding errors. -/
structure RelayCode (ι : Type) (n : ℕ) where
  M : Type
  [finite : Fintype M]
  [nonempty : Nonempty M]
  [space : MeasurableSpace M]
  [singleton : MeasurableSingletonClass M]
  send : M → Space n
  relay : ι → Space n → Space n
  measurable_relay : ∀ i, Measurable (relay i)
  strict : ∀ (i : ι) (t : Fin n) (x y : Space n),
    (∀ s < t, x s = y s) → relay i x t = relay i y t
  decode : Space n → M
  measurable_decode : Measurable decode

attribute [instance] RelayCode.finite RelayCode.nonempty RelayCode.space RelayCode.singleton

variable {ι : Type} {n : ℕ}

namespace RelayCode

variable (c : RelayCode ι n)

/-- One uniform message and one white noise vector for each relay. -/
abbrev Base := c.M × (ι → Space n)

/-- The last factor is the sink's white noise. -/
abbrev Sample := c.Base × Space n

def rate : ℝ := Real.log (Fintype.card c.M) / (n : ℝ)

theorem rate_nonneg : 0 ≤ c.rate :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := c.M)))
    (Nat.cast_nonneg _)

/-- Unit average power within every individual transmitted block. -/
def peak : Prop :=
  (∀ a, ‖c.send a‖ ^ 2 ≤ (n : ℝ)) ∧ ∀ i y, ‖c.relay i y‖ ^ 2 ≤ (n : ℝ)

def silence (ι : Type) (n : ℕ) : RelayCode ι n where
  M := Unit
  send := fun _ => 0
  relay := fun _ _ => 0
  measurable_relay := fun _ => measurable_const
  strict := fun _ _ _ _ _ => rfl
  decode := fun _ => ()
  measurable_decode := measurable_const

theorem silence_peak (ι : Type) (n : ℕ) : (silence ι n).peak := by
  simp [peak, silence]

variable [Fintype ι]

def baseLaw : Measure c.Base :=
  (Letters.Fano.uniform c.M).prod (Measure.pi (fun _ : ι => stdGaussian (Space n)))

instance baseLaw_probability : IsProbabilityMeasure c.baseLaw := by
  unfold baseLaw
  infer_instance

def law : Measure c.Sample := c.baseLaw.prod (stdGaussian (Space n))

instance law_probability : IsProbabilityMeasure c.law := by
  unfold law
  infer_instance

theorem message_law : c.baseLaw.map Prod.fst = Letters.Fano.uniform c.M :=
  measurePreserving_fst.map_eq

end RelayCode

namespace RelayChannel

variable [Fintype ι] (H : RelayChannel ι) (c : RelayCode ι n)

/-- A finite computation in topological order. At depth zero all tentative
relay words are zero. Each step computes one further layer exactly. -/
private def stage : ℕ → ι → c.Base → Space n
  | 0 => fun _ _ => 0
  | l + 1 => fun i w => c.relay i ((H.source i : ℝ) • c.send w.1 +
      (∑ j, (H.gain i j : ℝ) • stage l j w) + w.2 i)

private theorem stage_stable (i : ι) (w : c.Base) (l : ℕ) (hl : H.level i < l) :
    H.stage c l i w = H.stage c (H.level i + 1) i w := by
  induction l using Nat.strong_induction_on generalizing i with
  | ind l ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [stage, stage]
      refine congrArg (fun z : Space n => c.relay i ((H.source i : ℝ) • c.send w.1 + z + w.2 i)) ?_
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : H.gain i j = 0
      · simp [h]
      have hj := H.acyclic i j h
      rw [ih l (by omega) j (by omega), ih (H.level i) hl j hj]

/-- The actual transmitted word is well defined at every relay and for
every realization, including atypical noise vectors. -/
def transmit (i : ι) (w : c.Base) : Space n := H.stage c (H.level i + 1) i w

def observed (i : ι) (w : c.Base) : Space n :=
  (H.source i : ℝ) • c.send w.1 + (∑ j, (H.gain i j : ℝ) • H.transmit c j w) + w.2 i

theorem transmit_eq (i : ι) (w : c.Base) :
    H.transmit c i w = c.relay i (H.observed c i w) := by
  rw [transmit, stage, observed]
  refine congrArg (fun z : Space n => c.relay i ((H.source i : ℝ) • c.send w.1 + z + w.2 i)) ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : H.gain i j = 0
  · simp [h]
  rw [H.stage_stable c j w _ (H.acyclic i j h)]
  rfl

/-- Interference at the unique sink, before adding its own noise. -/
def signal (w : c.Base) : Space n := ∑ i, (H.sink i : ℝ) • H.transmit c i w

def received (w : c.Sample) : Space n := H.signal c w.1 + w.2

def error : ℝ := c.law.real {w | c.decode (H.received c w) ≠ w.1.1}

def messageOutput : Measure (c.M × Space n) :=
  c.law.map (fun w => (w.1.1, H.received c w))

def messageInfo : ℝ :=
  let J := H.messageOutput c
  (klDiv J (J.fst.prod J.snd)).toReal

/-- Expected unit power, separately at each transmitter. Integrability is
part of the condition since Lean's real integral is total. -/
def average : Prop :=
  (∫ a, ‖c.send a‖ ^ 2 ∂Letters.Fano.uniform c.M) ≤ (n : ℝ) ∧
  ∀ i, Integrable (fun w => ‖H.transmit c i w‖ ^ 2) c.baseLaw ∧
    (∫ w, ‖H.transmit c i w‖ ^ 2 ∂c.baseLaw) ≤ (n : ℝ)

def achievable (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ c : RelayCode ι n,
      c.peak ∧ R - ε ≤ c.rate ∧ H.error c ≤ ε

def capacity : ℝ := sSup {R | H.achievable R}

def averageAchievable (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ c : RelayCode ι n,
      H.average c ∧ R - ε ≤ c.rate ∧ H.error c ≤ ε

def averageCapacity : ℝ := sSup {R | H.averageAchievable R}

set_option maxHeartbeats 600000 in
private theorem measurable_input (i : ι) (x : ι → c.Base → Space n)
    (hx : ∀ j, Measurable (x j)) :
    Measurable (fun w : c.Base => (H.source i : ℝ) • c.send w.1 +
      (∑ j, (H.gain i j : ℝ) • x j w) + w.2 i) := by
  have hs : Measurable (fun w : c.Base => c.send w.1) :=
    (measurable_of_finite c.send).comp measurable_fst
  have hg : Measurable (fun w : c.Base => ∑ j, (H.gain i j : ℝ) • x j w) :=
    Finset.measurable_fun_sum _ fun j _ => (hx j).const_smul (H.gain i j : ℝ)
  exact ((hs.const_smul (H.source i : ℝ)).add hg).add ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_stage (l : ℕ) (i : ι) : Measurable (H.stage c l i) := by
  induction l generalizing i with
  | zero => rw [stage]; exact measurable_const
  | succ l ih =>
    rw [stage]
    exact (c.measurable_relay i).comp (H.measurable_input c i (H.stage c l) ih)

theorem measurable_transmit (i : ι) : Measurable (H.transmit c i) :=
  H.measurable_stage c _ i

theorem measurable_observed (i : ι) : Measurable (H.observed c i) :=
  H.measurable_input c i (H.transmit c) (H.measurable_transmit c)

theorem measurable_signal : Measurable (H.signal c) :=
  Finset.measurable_fun_sum _ fun i _ => (H.measurable_transmit c i).const_smul (H.sink i : ℝ)

theorem measurable_received : Measurable (H.received c) :=
  ((H.measurable_signal c).comp measurable_fst).add measurable_snd

theorem measurable_failure : MeasurableSet {w | c.decode (H.received c w) ≠ w.1.1} :=
  (measurableSet_eq_fun (c.measurable_decode.comp (H.measurable_received c))
    measurable_fst.fst).compl

instance messageOutput_probability : IsProbabilityMeasure (H.messageOutput c) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.fst.prodMk (H.measurable_received c)).aemeasurable).mpr inferInstance

theorem messageOutput_fst : (H.messageOutput c).fst = Letters.Fano.uniform c.M := by
  rw [messageOutput, Measure.fst_map_prodMk measurable_fst.fst (H.measurable_received c)]
  change c.law.map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, RelayCode.law, measurePreserving_fst.map_eq]
  exact c.message_law

theorem messageInfo_finite :
    let J := H.messageOutput c
    klDiv J (J.fst.prod J.snd) ≠ ∞ := by
  simp only [messageOutput_fst]
  exact Letters.Fano.fano_ne_top _

/-- Fano's inequality with the actual error of the unique sink. -/
theorem fano :
    (1 - H.error c) * Real.log (Fintype.card c.M) - Real.log 2 ≤ H.messageInfo c := by
  let A : Set (c.M × Space n) := {w | c.decode w.2 = w.1}
  have hm : MeasurableSet A :=
    measurableSet_eq_fun (c.measurable_decode.comp measurable_snd) measurable_fst
  have hu (y : Space n) : Set.Subsingleton {i | (i,y) ∈ A} := by
    intro i hi j hj
    exact (show c.decode y = i from hi).symm.trans hj
  have he : H.error c = (H.messageOutput c).real Aᶜ := by
    rw [messageOutput, map_measureReal_apply
      (measurable_fst.fst.prodMk (H.measurable_received c)) hm.compl]
    rfl
  rw [he, measureReal_compl hm, probReal_univ, sub_sub_cancel]
  simp only [messageInfo, messageOutput_fst]
  exact Letters.Fano.fano_lower_log_two _ hm hu

theorem fano_per_use :
    (1 - H.error c) * c.rate - Real.log 2 / (n : ℝ) ≤ H.messageInfo c / (n : ℝ) := by
  rw [RelayCode.rate, ← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right (H.fano c) (Nat.cast_nonneg _)

/-- The expected-power constraint follows from a uniform bound on the
word sent on each trajectory. -/
theorem average_of_peak (hp : c.peak) : H.average c := by
  constructor
  · have h := integral_mono (μ := Letters.Fano.uniform c.M) (f := fun a => ‖c.send a‖ ^ 2)
      Integrable.of_finite (integrable_const (n : ℝ)) hp.1
    rwa [integral_const, probReal_univ, one_smul] at h
  · intro i
    have hu (w : c.Base) : ‖H.transmit c i w‖ ^ 2 ≤ (n : ℝ) := by
      rw [H.transmit_eq]
      exact hp.2 i _
    have hi : Integrable (fun w => ‖H.transmit c i w‖ ^ 2) c.baseLaw := by
      apply (integrable_const (n : ℝ)).mono'
        (((H.measurable_transmit c i).norm.pow_const 2).aestronglyMeasurable)
      filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hu w
    have h := integral_mono hi (integrable_const (n : ℝ)) hu
    rw [integral_const, probReal_univ, one_smul] at h
    exact ⟨hi, h⟩

theorem averageAchievable_of_achievable {R : ℝ} (h : H.achievable R) :
    H.averageAchievable R := by
  refine ⟨h.1, fun ε hε N => ?_⟩
  obtain ⟨l, hl, hN, x, hp, hr, he⟩ := h.2 ε hε N
  exact ⟨l, hl, hN, x, H.average_of_peak x hp, hr, he⟩

theorem zero_achievable : H.achievable 0 := by
  refine ⟨le_rfl, fun ε hε N => ⟨N+1, Nat.succ_pos _, Nat.le_succ _, RelayCode.silence ι _,
    RelayCode.silence_peak ι _, (sub_nonpos.mpr hε.le).trans (RelayCode.rate_nonneg _), ?_⟩⟩
  let x := RelayCode.silence ι (N+1)
  have he : {w | x.decode (H.received x w) ≠ w.1.1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h (Unit.ext _ _)
  change H.error x ≤ ε
  rw [error, he, measureReal_empty]
  exact hε.le

/-- A converse can be proved at the actual block length. This passage
to reliable rates requires no bound on the growth of the message sets. -/
theorem averageAchievable_le {B R : ℝ}
    (hUpper : ∀ (n : ℕ), 0 < n → ∀ c : RelayCode ι n, H.average c →
      (1 - H.error c) * c.rate - Real.log 2 / (n : ℝ) ≤ B)
    (h : H.averageAchievable R) : R ≤ B := by
  let f := fun ε : ℝ => (1 - ε) * (R - ε) - ε
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
  obtain ⟨l, hl, hNl, x, hp, hr, he⟩ := h.2 ε hε (N + 1)
  have hl' : 1 / (l : ℝ) ≤ ε :=
    (one_div_le_one_div_of_le (by positivity)
      (show (N : ℝ) + 1 ≤ l by exact_mod_cast hNl)).trans hN.le
  have hl₂ : Real.log 2 / (l : ℝ) ≤ ε := by
    have hu : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)).trans hl'
  exact (sub_le_sub ((mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (le_of_lt hε'))).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) x.rate_nonneg)) hl₂).trans
      (hUpper l hl x hp)

/-- The same value under both power conventions follows from the stronger
lower and upper bounds. The rate in the upper bound includes Fano's loss. -/
theorem capacity_eq_of_fano {R : ℝ} (hLower : H.achievable R)
    (hUpper : ∀ (n : ℕ), 0 < n → ∀ c : RelayCode ι n, H.average c →
      (1 - H.error c) * c.rate - Real.log 2 / (n : ℝ) ≤ R) :
    H.capacity = R ∧ H.averageCapacity = R := by
  have hu : ∀ r ∈ {r | H.averageAchievable r}, r ≤ R :=
    fun _ h => H.averageAchievable_le hUpper h
  have hp : ∀ r ∈ {r | H.achievable r}, r ≤ R :=
    fun _ h => hu _ (H.averageAchievable_of_achievable h)
  have ha := H.averageAchievable_of_achievable hLower
  exact ⟨le_antisymm (csSup_le ⟨R, hLower⟩ hp) (le_csSup ⟨R, hp⟩ hLower),
    le_antisymm (csSup_le ⟨R, ha⟩ hu) (le_csSup ⟨R, hu⟩ ha)⟩

/-- It suffices to bound the actual message-to-sink mutual information. -/
theorem capacity_eq_of_bounds {R : ℝ} (hLower : H.achievable R)
    (hUpper : ∀ (n : ℕ), 0 < n → ∀ c : RelayCode ι n, H.average c →
      H.messageInfo c / (n : ℝ) ≤ R) :
    H.capacity = R ∧ H.averageCapacity = R :=
  H.capacity_eq_of_fano hLower fun l hl x hp => (H.fano_per_use x).trans (hUpper l hl x hp)

end RelayChannel
end Networks
