import Networks.EnumWitnessCode

/-! A finite successful-path certificate is realized by a single peak
code. Induction on the acyclic network identifies the actual received
words on every covered noise sample, including the direct source term. -/

noncomputable section

namespace Networks.Enum

open Letters.Channel

variable {ι : Type} [Fintype ι] {n N m : ℕ} {H : FullRelayChannel ι}
    {p : Fin N → Path ι n}

namespace Witness

variable {a : Fin N} {w : (Fin m × (ι → Space n)) × Space n}

theorem mem_window (hw : Inside (p a) w) (i : Option ι) (t : Fin n) :
    (mean H (p a) i t : ℝ) + noise w i t ∈ window H i p a t :=
  ⟨add_le_add_right (hw i t).1 _, add_lt_add_right (hw i t).2 _⟩

private theorem word_sum_apply (x : ι → Space n) (t : Fin n) :
    (∑ i, x i) t = ∑ i, x i t :=
  map_sum (EuclideanSpace.proj t : Space n →L[ℝ] ℝ) x Finset.univ

theorem transmit (v : Valid H m p) (hu : w.1.1.val = (p a).msg) (hw : Inside (p a) w)
    (i : ι) :
    H.toRelayChannel.transmit (code v) i w.1 = signalWord (p a) (some i) := by
  induction i using WellFounded.induction (measure (fun i => H.level i)).wf with
  | h i ih =>
    refine (H.toRelayChannel.transmit_eq (code v) i w.1).trans ?_
    apply code_relay v
    intro t
    have he : H.toRelayChannel.observed (code v) i w.1 t =
        (mean H (p a) (some i) t : ℝ) + noise w (some i) t := by
      simp only [RelayChannel.observed, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        word_sum_apply, code_send v hu, signalWord_apply, mean, Rat.cast_add, Rat.cast_mul,
        Rat.cast_sum, noise]
      refine congrArg (· + w.1.2 i t) (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
      intro j _
      by_cases hj : H.gain i j = 0
      · simp [hj]
      rw [ih j (H.acyclic i j hj), signalWord_apply]
    rw [he]
    exact mem_window hw _ _

theorem decode (v : Valid H m p) (hu : w.1.1.val = (p a).msg) (hw : Inside (p a) w) :
    (code v).decode (H.received (code v) w) = w.1.1 := by
  apply code_decode v hu
  intro t
  have he : H.received (code v) w t = (mean H (p a) none t : ℝ) + noise w none t := by
    simp only [FullRelayChannel.received, FullRelayChannel.signal, RelayChannel.signal,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, word_sum_apply, code_send v hu,
      transmit v hu hw, signalWord_apply, mean, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, noise]
  rw [he]
  exact mem_window hw _ _

end Witness

theorem witness (v : Valid H m p) :
    ∃ c : RelayCode ι n, c.peak ∧ ∃ e : c.M ≃ Fin m, ∀ w : c.Sample,
      Covered p (fun x => (e x).val) w → c.decode (H.received c w) = w.1.1 := by
  refine ⟨Witness.code v, Witness.code_peak v, Equiv.refl (Fin m), ?_⟩
  rintro w ⟨a, hu, hw⟩
  exact Witness.decode v (a := a) (w := w) hu hw

end Networks.Enum
