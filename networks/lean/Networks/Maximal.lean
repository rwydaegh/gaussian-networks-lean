import Networks.RelayModel

/-! Expurgation for a single source under the per-word power constraint. -/

noncomputable section

namespace Networks

open Letters.Channel MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι : Type} {n : ℕ}

namespace RelayCode

variable (c : RelayCode ι n)

/-- Keep a nonempty subset of source words. Redirect a discarded decoder
output to a fixed retained message. The relays use their original maps. -/
def restrict (s : Finset c.M) (hs : s.Nonempty) : RelayCode ι n := by
  classical
  let fallback : (s : Set c.M) := ⟨hs.choose, hs.choose_spec⟩
  let pick : c.M → (s : Set c.M) := fun a => if h : a ∈ s then ⟨a, h⟩ else fallback
  exact {
    M := (s : Set c.M)
    nonempty := ⟨fallback⟩
    send := fun a => c.send a.1
    relay := c.relay
    measurable_relay := c.measurable_relay
    strict := c.strict
    decode := pick ∘ c.decode
    measurable_decode := (measurable_of_finite pick).comp c.measurable_decode
  }

theorem restrict_decode (s : Finset c.M) (hs : s.Nonempty)
    (a : (s : Set c.M)) (y : Space n) (ha : c.decode y = a.1) :
    (c.restrict s hs).decode y = a := by
  simp [restrict, ha]

theorem restrict_peak {s : Finset c.M} {hs : s.Nonempty} (hp : c.peak) :
    (c.restrict s hs).peak :=
  ⟨fun a => hp.1 a.1, hp.2⟩

end RelayCode

namespace RelayChannel

variable [Fintype ι] (H : RelayChannel ι) (c : RelayCode ι n)

private abbrev Noise (ι : Type) (n : ℕ) := (ι → Space n) × Space n

private def noiseLaw : Measure (Noise ι n) :=
  (Measure.pi (fun _ : ι => stdGaussian (Space n))).prod (stdGaussian (Space n))

private instance : IsProbabilityMeasure (noiseLaw (ι := ι) (n := n)) := by
  unfold noiseLaw
  infer_instance

private theorem map_law_noise : c.law.map MeasurableEquiv.prodAssoc =
    (Letters.Fano.uniform c.M).prod (noiseLaw (ι := ι) (n := n)) :=
  Measure.prodAssoc_prod

/-- Error when the source sends a fixed message and all noises have their
original independent Gaussian laws. -/
def conditionalError (a : c.M) : ℝ :=
  (noiseLaw (ι := ι) (n := n)).real
    {z | c.decode (H.received c ((a, z.1), z.2)) ≠ a}

theorem conditionalError_nonneg (a : c.M) : 0 ≤ H.conditionalError c a :=
  ENNReal.toReal_nonneg

/-- The probability of failure and message `a` is the conditional error
times the uniform probability of `a`. -/
theorem error_on_message (a : c.M) :
    c.law.real {w | w.1.1 = a ∧ c.decode (H.received c w) ≠ w.1.1} =
      H.conditionalError c a / (Fintype.card c.M : ℝ) := by
  let E : Set (Noise ι n) := {z | c.decode (H.received c ((a, z.1), z.2)) ≠ a}
  have hE : MeasurableSet E := (H.measurable_failure c).preimage
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have heq : {w | w.1.1 = a ∧ c.decode (H.received c w) ≠ w.1.1} =
      MeasurableEquiv.prodAssoc ⁻¹' ({a} ×ˢ E) := by
    ext w
    rcases w with ⟨⟨b, z⟩, t⟩
    change (b = a ∧ c.decode (H.received c ((b, z), t)) ≠ b) ↔
      (b = a ∧ c.decode (H.received c ((a, z), t)) ≠ a)
    constructor <;> rintro ⟨rfl, he⟩ <;> exact ⟨rfl, he⟩
  rw [heq, measureReal_def, ← Measure.map_apply MeasurableEquiv.prodAssoc.measurable
    ((measurableSet_singleton a).prod hE), map_law_noise, Measure.prod_prod,
    ENNReal.toReal_mul, Letters.Fano.uniform, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, mul_comm]
  rfl

theorem error_eq_mean : H.error c = (∑ a, H.conditionalError c a) / (Fintype.card c.M : ℝ) := by
  let E : Set (c.M × Noise ι n) :=
    {p | c.decode (H.received c ((p.1, p.2.1), p.2.2)) ≠ p.1}
  have hE : MeasurableSet E :=
    (H.measurable_failure c).preimage MeasurableEquiv.prodAssoc.symm.measurable
  rw [error, measureReal_def]
  change (c.law (MeasurableEquiv.prodAssoc ⁻¹' E)).toReal = _
  rw [← Measure.map_apply MeasurableEquiv.prodAssoc.measurable hE, map_law_noise,
    Measure.prod_apply hE, Letters.Fano.uniform, lintegral_smul_measure, smul_eq_mul,
    lintegral_count, tsum_fintype, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    div_eq_mul_inv, mul_comm]
  rfl

/-- The maximal error is the largest of the conditional errors. -/
def maximalError : ℝ :=
  (Finset.univ : Finset c.M).sup' Finset.univ_nonempty (H.conditionalError c)

theorem maximalError_le_iff {e : ℝ} :
    H.maximalError c ≤ e ↔ ∀ a, H.conditionalError c a ≤ e := by
  simp [maximalError, Finset.sup'_le_iff]

theorem error_le_of_maximalError_le {e : ℝ} (he : H.maximalError c ≤ e) :
    H.error c ≤ e := by
  rw [H.error_eq_mean c, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := c.M)), mul_comm]
  calc
    _ ≤ ∑ _a : c.M, e :=
      Finset.sum_le_sum fun a _ => (H.maximalError_le_iff c).mp he a
    _ = _ := by simp

private theorem restrict_transmit (s : Finset c.M) (hs : s.Nonempty)
    (a : (s : Set c.M)) (z : ι → Space n) (i : ι) :
    H.transmit (c.restrict s hs) i (a, z) = H.transmit c i (a.1, z) := by
  suffices hh : ∀ l : ℕ, ∀ j : ι, H.level j = l →
      H.transmit (c.restrict s hs) j (a, z) = H.transmit c j (a.1, z) by
    exact hh _ i rfl
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro j hj
    rw [H.transmit_eq, H.transmit_eq, observed, observed]
    change c.relay j ((H.source j : ℝ) • c.send a.1 + _ + z j) =
      c.relay j ((H.source j : ℝ) • c.send a.1 + _ + z j)
    refine congrArg (fun q : Space n => c.relay j ((H.source j : ℝ) • c.send a.1 + q + z j)) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : H.gain j k = 0
    · simp [hk]
    rw [ih _ (hj ▸ H.acyclic j k hk) k rfl]

private theorem restrict_received (s : Finset c.M) (hs : s.Nonempty)
    (a : (s : Set c.M)) (z : Noise ι n) :
    H.received (c.restrict s hs) ((a, z.1), z.2) = H.received c ((a.1, z.1), z.2) := by
  simp only [received, signal, H.restrict_transmit c s hs a z.1]

theorem conditionalError_restrict_le (s : Finset c.M) (hs : s.Nonempty) (a : (s : Set c.M)) :
    H.conditionalError (c.restrict s hs) a ≤ H.conditionalError c a.1 := by
  unfold conditionalError
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change (c.restrict s hs).decode (H.received (c.restrict s hs) ((a, z.1), z.2)) ≠ a at hz
  rw [H.restrict_received c s hs] at hz
  exact fun ha => hz (c.restrict_decode s hs a _ ha)

/-- For a positive bound on average error, retain at least half the words
and at most double the error bound. -/
theorem expurgate (hp : c.peak) {δ : ℝ} (hδ : 0 < δ) (he : H.error c ≤ δ) :
    ∃ d : RelayCode ι n, d.peak ∧ H.maximalError d ≤ 2 * δ ∧
      Fintype.card c.M ≤ 2 * Fintype.card d.M := by
  classical
  let good := Finset.univ.filter (fun a : c.M => H.conditionalError c a ≤ 2 * δ)
  let bad := Finset.univ.filter (fun a : c.M => ¬ H.conditionalError c a ≤ 2 * δ)
  have hcard : good.card + bad.card = Fintype.card c.M := by
    simpa [good, bad] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset c.M)) (fun a => H.conditionalError c a ≤ 2 * δ)
  have hsum : (∑ a, H.conditionalError c a) ≤ δ * (Fintype.card c.M : ℝ) := by
    rw [H.error_eq_mean c, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := c.M))] at he
    exact he
  have hbad : (bad.card : ℝ) * (2 * δ) ≤ δ * (Fintype.card c.M : ℝ) := calc
    _ = ∑ _a ∈ bad, 2 * δ := by simp
    _ ≤ ∑ a ∈ bad, H.conditionalError c a := by
      exact Finset.sum_le_sum fun a ha => (lt_of_not_ge (Finset.mem_filter.mp ha).2).le
    _ ≤ ∑ a, H.conditionalError c a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
        H.conditionalError_nonneg c a
    _ ≤ _ := hsum
  have hhalf : Fintype.card c.M ≤ 2 * good.card := by
    have hcard' : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card c.M : ℝ) := by
      exact_mod_cast hcard
    have hle : (bad.card : ℝ) * 2 ≤ (Fintype.card c.M : ℝ) := by
      apply le_of_mul_le_mul_right _ hδ
      simpa [mul_assoc, mul_comm, mul_left_comm] using hbad
    exact_mod_cast (show (Fintype.card c.M : ℝ) ≤ 2 * (good.card : ℝ) by linarith)
  have hs : good.Nonempty := Finset.card_pos.mp
    (by have := Fintype.card_pos (α := c.M); omega)
  refine ⟨c.restrict good hs, c.restrict_peak hp, (H.maximalError_le_iff _).mpr ?_, ?_⟩
  · intro a
    exact (H.conditionalError_restrict_le c good hs a).trans (Finset.mem_filter.mp a.property).2
  · change Fintype.card c.M ≤ 2 * Fintype.card (↥good)
    rwa [Fintype.card_coe]

/-- Rate under per-word power and maximal error. The block length and the
rate unit are the same as for the original achievable region. -/
def maximalAchievable (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ ∃ c : RelayCode ι n,
      c.peak ∧ R - ε ≤ c.rate ∧ H.maximalError c ≤ ε

def maximalCapacity : ℝ := sSup {R | H.maximalAchievable R}

theorem maximalAchievable_iff {R : ℝ} : H.maximalAchievable R ↔ H.achievable R := by
  constructor
  · intro h
    refine ⟨h.1, fun ε hε N => ?_⟩
    obtain ⟨l, hl, hN, x, hp, hr, he⟩ := h.2 ε hε N
    exact ⟨l, hl, hN, x, hp, hr, H.error_le_of_maximalError_le x he⟩
  · intro h
    refine ⟨h.1, fun ε hε N => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    obtain ⟨l, hl, hNl, x, hp, hr, he⟩ := h.2 (ε / 2) (by positivity) (max N (k + 1))
    obtain ⟨y, hyp, hye, hycard⟩ := H.expurgate x hp (by positivity) he
    have hlk : (k : ℝ) + 1 ≤ l := by exact_mod_cast (le_max_right N (k + 1)).trans hNl
    have hloss : Real.log 2 / (l : ℝ) ≤ ε / 2 := by
      have hlog : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _)).trans
        ((one_div_le_one_div_of_le (by positivity) hlk).trans hk.le)
    have hlogs : Real.log (Fintype.card x.M) ≤ Real.log 2 + Real.log (Fintype.card y.M) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
      apply Real.log_le_log (by positivity)
      exact_mod_cast hycard
    have hrate : x.rate ≤ Real.log 2 / (l : ℝ) + y.rate := by
      rw [RelayCode.rate, RelayCode.rate, ← add_div]
      exact div_le_div_of_nonneg_right hlogs (Nat.cast_nonneg _)
    exact ⟨l, hl, (le_max_left _ _).trans hNl, y, hyp, by linarith, by linarith⟩

theorem maximalAchievable_eq_achievable : H.maximalAchievable = H.achievable :=
  funext fun _ => propext H.maximalAchievable_iff

theorem maximalCapacity_eq_capacity : H.maximalCapacity = H.capacity := by
  simp only [maximalCapacity, capacity, H.maximalAchievable_eq_achievable]

end RelayChannel
end Networks
