import Networks.RelayModel

/-!
A finite acyclic scalar network with a possible direct link.
The code, noise law, strictly causal relay dynamics and both power constraints
are unchanged. Only the signal at the sink acquires a further summand.
-/

noncomputable section
namespace Networks
open Letters.Channel MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Topology ENNReal

structure FullRelayChannel (ι : Type) [Fintype ι] extends RelayChannel ι where
  direct : ℚ

variable {ι : Type} {n : ℕ} [Fintype ι]

def RelayChannel.withDirect (H : RelayChannel ι) (d : ℚ) : FullRelayChannel ι :=
  ⟨H,d⟩

namespace FullRelayChannel
variable (H : FullRelayChannel ι) (c : RelayCode ι n)

abbrev average : Prop := H.toRelayChannel.average c

def signal (w : c.Base) : Space n :=
  (H.direct : ℝ) • c.send w.1 + H.toRelayChannel.signal c w

def received (w : c.Sample) : Space n := H.signal c w.1 + w.2

def error : ℝ := c.law.real {w | c.decode (H.received c w) ≠ w.1.1}

def messageOutput : Measure (c.M × Space n) :=
  c.law.map (fun w => (w.1.1, H.received c w))

def messageInfo : ℝ :=
  let J := H.messageOutput c
  (klDiv J (J.fst.prod J.snd)).toReal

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

theorem measurable_signal : Measurable (H.signal c) :=
  (((measurable_of_finite c.send).comp measurable_fst).const_smul (H.direct : ℝ)).add
    (H.toRelayChannel.measurable_signal c)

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

theorem average_of_peak (hp : c.peak) : H.average c :=
  H.toRelayChannel.average_of_peak c hp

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

end FullRelayChannel

namespace RelayChannel
variable (H : RelayChannel ι)
@[simp] theorem withDirect_zero_signal (c : RelayCode ι n) :
    (H.withDirect 0).signal c = H.signal c := by
  funext w
  simp [withDirect, FullRelayChannel.signal]

@[simp] theorem withDirect_zero_received (c : RelayCode ι n) :
    (H.withDirect 0).received c = H.received c := by
  funext w
  simp [FullRelayChannel.received, received]

@[simp] theorem withDirect_zero_error (c : RelayCode ι n) :
    (H.withDirect 0).error c = H.error c := by
  simp [FullRelayChannel.error, error]

@[simp] theorem withDirect_zero_achievable :
    (H.withDirect 0).achievable = H.achievable := by
  funext R
  simp only [FullRelayChannel.achievable, achievable, withDirect_zero_error]

@[simp] theorem withDirect_zero_averageAchievable :
    (H.withDirect 0).averageAchievable = H.averageAchievable := by
  funext R
  simp only [FullRelayChannel.averageAchievable, averageAchievable, withDirect_zero_error]
  rfl

@[simp] theorem withDirect_zero_capacity :
    (H.withDirect 0).capacity = H.capacity := by
  simp [FullRelayChannel.capacity, capacity]

@[simp] theorem withDirect_zero_averageCapacity :
    (H.withDirect 0).averageCapacity = H.averageCapacity := by
  simp [FullRelayChannel.averageCapacity, averageCapacity]

end RelayChannel
end Networks
