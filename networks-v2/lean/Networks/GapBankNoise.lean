import Networks.GapBankNoiseLaw
import Networks.GapBankNoiseTail
import Networks.LocalBooks

/-! Reliable coding through a bounded, one-block amplify-and-forward bank. -/

noncomputable section

namespace Networks.Gap

open MeasureTheory ProbabilityTheory Letters Letters.Channel
open scoped ENNReal Classical

variable {m n : ℕ}

/-- The event that the half-gain observation exceeds a relay's energy ceiling. -/
def bankClipEvent {Ω : Type*} (x : Ω → Space n) (w : Ω → BankNoise m n) : Set Ω :=
  ⋃ a : Fin m, {z | ¬ ‖(1 / 2 : ℝ) • (x z + (w z).1 a)‖ ^ 2 ≤ (n : ℝ)}

private theorem measurable_bankClipEvent {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → Space n} {w : Ω → BankNoise m n} (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet (bankClipEvent x w) := by
  apply MeasurableSet.iUnion
  intro a
  have hsum : Measurable (fun z => x z + (w z).1 a) :=
    hx.add (((measurable_pi_apply a).comp measurable_fst).comp hw)
  have he : Measurable (fun z => ‖(1 / 2 : ℝ) • (x z + (w z).1 a)‖ ^ 2) := by
    fun_prop
  exact (measurableSet_le he measurable_const).compl

/-- Uniform in the peak-bounded word: the chance of any clipping is at
most 6m/n. The number of relays may be fixed while the word length grows. -/
theorem bank_clip_probability (hn : 0 < n) (x : Space n) (hx : ‖x‖ ^ 2 ≤ (n : ℝ)) :
    (bankNoiseLaw m n).real (bankClipEvent (fun _ => x) id) ≤ 6 * (m : ℝ) / n := by
  let γ := stdGaussian (Space n)
  let A : Set (Space n) := {w | ¬ ‖(1 / 2 : ℝ) • (x + w)‖ ^ 2 ≤ (n : ℝ)}
  have ht : Measurable (fun w : Space n => ‖(1 / 2 : ℝ) • (x + w)‖ ^ 2) := by fun_prop
  have hm : MeasurableSet A := (measurableSet_le ht measurable_const).compl
  have he : bankClipEvent (fun _ => x) (id : BankNoise m n → _) =
      ⋃ a : Fin m, (fun w : BankNoise m n => w.1 a) ⁻¹' A := rfl
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (6 : ℝ) / n := by
      apply Finset.sum_le_sum
      intro a _
      have hp : MeasurePreserving (fun w : BankNoise m n => w.1 a) (bankNoiseLaw m n) γ :=
        (measurePreserving_eval _ a).comp measurePreserving_fst
      rw [hp.measureReal_preimage hm.nullMeasurableSet]
      exact single_bank_clip hn x hx
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem bank_clip_average {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {x : M → Space n} (hm : Measurable x) (hn : 0 < n)
    (hx : ∀ a, ‖x a‖^2 ≤ (n : ℝ)) :
    (μ.prod (bankNoiseLaw m n)).real (bankClipEvent (x ∘ Prod.fst) Prod.snd) ≤
      6 * (m : ℝ) / n := by
  have hc : (0 : ℝ) ≤ 6 * (m : ℝ) / n := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff hc).mp
  rw [ofReal_measureReal, Measure.prod_apply
    (measurable_bankClipEvent (hm.comp measurable_fst) measurable_snd)]
  calc
    _ ≤ ∫⁻ _ : M, ENNReal.ofReal (6 * (m : ℝ) / n) ∂μ := by
      apply lintegral_mono
      intro a
      have hs : Prod.mk a ⁻¹' bankClipEvent (x ∘ Prod.fst) (Prod.snd : M × BankNoise m n → _) =
          bankClipEvent (fun _ => x a) id := by
        ext w
        simp [bankClipEvent]
      dsimp only
      rw [hs, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (bank_clip_probability hn (x a) (hx a))
    _ = _ := by simp

private theorem bank_receive_no_clip {x : Space n} {w : BankNoise m n}
    (h : w ∉ bankClipEvent (fun _ => x) id) :
    bankReceive x w = ((m : ℝ) / 2) • x + bankIdealNoise w := by
  have hc (a : Fin m) : ‖(1 / 2 : ℝ) • (x + w.1 a)‖ ^ 2 ≤ (n : ℝ) :=
    not_not.mp fun ha => h (Set.mem_iUnion.mpr ⟨a, ha⟩)
  simp only [bankReceive, bankForward, Parity.clip, hc, ite_true]
  simp only [smul_add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_smul, bankIdealNoise]
  rw [show (m : ℝ) * (1 / 2) = (m : ℝ) / 2 by ring]
  abel

/-- An attempted downstream decode uses the bank's actual clipped waveform. -/
def bankMiss {M A : Type} [MeasurableSpace A] (rx : Parity.Rx A n)
    (signal : M → Space n) (label : M → A) : Set (M × BankNoise m n) :=
  {z | rx.read (bankReceive (signal z.1) z.2) ≠ label z.1}

theorem measurable_bankMiss {M A : Type} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (rx : Parity.Rx A n) (signal : M → Space n) (label : M → A) :
    MeasurableSet (bankMiss (m := m) rx signal label) :=
  (measurableSet_eq_fun
    (rx.meas.comp (measurable_bankReceive ((measurable_of_finite signal).comp measurable_fst)
      measurable_snd)) ((measurable_of_finite label).comp measurable_fst)).compl

/-- A unit-power Gaussian codebook works through the clipped relay bank.
The receiving decoder scales by the ideal noise's inverse standard deviation.
The only additional errors are contained in the clipping event. -/
theorem bank_books {r ε : ℝ} (hr : r < Real.log (1 + (m : ℝ)^2 / (m + 4)) / 2)
    (he : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
    ∀ {M A : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
      [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] (a : M → A),
    Real.log (Fintype.card A : ℝ) / n ≤ r →
    ∃ L : Parity.UnitLink A n,
      ((Fano.uniform M).prod (bankNoiseLaw m n)).real (bankMiss L.rx (L.tx.send ∘ a) a) ≤ ε := by
  have hr' : r < Real.log (1 + bankEffectiveGain m ^ 2 * 1) / 2 := by
    simpa only [bankEffectiveGain_sq, mul_one] using hr
  obtain ⟨N₁, hN₁⟩ := Parity.awgn_books zero_lt_one hr' (half_pos he)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (6 * (m : ℝ) / (ε / 2))
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hN M A _ _ _ _ _ _ _ _ a ha
  obtain ⟨x, d, hx, hd, hErr⟩ := hN₁ n hn (le_trans (le_max_left ..) hN) a ha
  let tx : Parity.Tx A n := ⟨x, by simpa only [mul_one] using hx⟩
  let rx : Parity.Rx A n :=
    ⟨fun y => d (bankNormalize m • y), hd.comp (by fun_prop)⟩
  let I := Parity.AnalogBooks.miss (⟨d, hd⟩ : Parity.Rx A n) (fun u =>
    bankEffectiveGain m • x (a u)) a
  let L : M × BankNoise m n → M × Space n :=
    fun z => (z.1, bankNormalize m • bankIdealNoise z.2)
  have hL : MeasurePreserving L ((Fano.uniform M).prod (bankNoiseLaw m n))
      ((Fano.uniform M).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod bankNormalizeNoise_law
  let C := bankClipEvent ((x ∘ a) ∘ Prod.fst) (Prod.snd : M × BankNoise m n → _)
  have hC : ((Fano.uniform M).prod (bankNoiseLaw m n)).real C ≤ ε / 2 := by
    apply (bank_clip_average (measurable_of_finite (x ∘ a)) hn (fun u => tx.peak (a u))).trans
    have hN₂n : (N₂ : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right ..) hN)
    have h := (div_le_iff₀ (half_pos he)).mp (hN₂.trans hN₂n)
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by simpa [mul_comm] using h)
  refine ⟨⟨tx, rx⟩, (measureReal_mono (s₂ := C ∪ L ⁻¹' I) ?_).trans
    ((measureReal_union_le _ _).trans ?_)⟩
  · intro z hz
    by_contra hb
    have hc : z.2 ∉ bankClipEvent (fun _ => x (a z.1)) id :=
      fun h => hb (Or.inl (by simpa only [C, bankClipEvent, Set.mem_iUnion, Set.mem_ofPred_eq,
        Function.comp_apply, id_eq] using h))
    have hrecv := bank_receive_no_clip hc
    have hw : bankNormalize m • bankReceive (x (a z.1)) z.2 =
        bankEffectiveGain m • x (a z.1) + bankNormalize m • bankIdealNoise z.2 := by
      rw [hrecv, smul_add, smul_smul, bankEffectiveGain]
    apply hz
    change d (bankNormalize m • bankReceive (x (a z.1)) z.2) = a z.1
    rw [hw]
    exact not_ne_iff.mp (fun h => hb (Or.inr h))
  · rw [hL.measureReal_preimage (Parity.AnalogBooks.measurable_miss _ _ _).nullMeasurableSet]
    exact (add_le_add hC hErr).trans (by linarith)

end Networks.Gap

#print axioms Networks.Gap.bank_books
