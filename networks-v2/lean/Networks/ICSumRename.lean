import Networks.ICSumBase
import Networks.ICSumAppendCode
import Networks.PriceReindex

/-! A common bijection on transmitters and receivers preserves the two
operational sum capacities. The message alphabets may differ by sender. -/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

variable {ι κ : Type} [Fintype ι] [Fintype κ] (H : ScalarIC ι) (e : ι ≃ κ)

private theorem error_reindex {n : ℕ} (u : κ → User n) :
    H.jointError (u ∘ e) = (Price.reindex e H).jointError u := by
  let f : Sample u → Sample (u ∘ e) := fun w => (fun i => w.1 (e i), fun i => w.2 (e i))
  have hm : MeasurePreserving f (law u) (law (u ∘ e)) :=
    (measurePreserving_piCongrLeft (fun i => Fano.uniform (u i).M) e).symm.prod
      (measurePreserving_piCongrLeft (fun _ : κ => stdGaussian (Space n)) e).symm
  have he : f ⁻¹' Separate.bad H (u ∘ e) = Separate.bad (Price.reindex e H) u := by
    ext w
    have hr (i : ι) : (Price.reindex e H).received u (e i) w =
        H.received (u ∘ e) i (f w) := by
      rw [received, Price.reindex_signal]
      rfl
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨e i, ?_⟩
      rw [hr]
      exact hi
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hr] at hj
      exact ⟨i, hj⟩
  have ha := hm.measure_preimage (Separate.measurable_bad H (u ∘ e)).nullMeasurableSet
  rw [he] at ha
  exact congrArg ENNReal.toReal ha.symm

/-- Pull a simultaneous achievable vector back to the original indexing. -/
theorem region_of_reindex {R : κ → ℝ} (hR : R ∈ (Price.reindex e H).region) :
    R ∘ e ∈ H.region := by
  refine ⟨fun i => hR.1 (e i), fun ε he N => ?_⟩
  obtain ⟨n, hn, hN, u, hp, hr, herr⟩ := hR.2 ε he N
  refine ⟨n, hn, hN, u ∘ e, ?_, fun i => hr (e i), (H.error_reindex e u).trans_le herr⟩
  intro i
  simpa only [Function.comp_apply, Price.reindex_power, Equiv.symm_apply_apply] using hp (e i)

/-- The expected energy of each word is determined by its own sender's
uniform message. Changing the other coordinate names leaves it unchanged. -/
theorem averageRegion_of_reindex {R : κ → ℝ} (hR : R ∈ (Price.reindex e H).averageRegion) :
    R ∘ e ∈ H.averageRegion := by
  refine ⟨fun i => hR.1 (e i), fun ε he N => ?_⟩
  obtain ⟨n, hn, hN, u, hp, hr, herr⟩ := hR.2 ε he N
  refine ⟨n, hn, hN, u ∘ e, ?_, fun i => hr (e i), (H.error_reindex e u).trans_le herr⟩
  intro i
  refine ⟨Integrable.of_finite, ?_⟩
  have hb := (hp (e i)).2
  rw [expected_energy_eq u (e i), Price.reindex_power, Equiv.symm_apply_apply] at hb
  rw [expected_energy_eq (u ∘ e) i]
  exact hb

omit [Fintype ι] [Fintype κ] in
private theorem reindex_symm : Price.reindex e.symm (Price.reindex e H) = H := by
  cases H
  simp [Price.reindex]

/-- A common renaming of senders and receivers preserves the supremum
under both per-word and expected power constraints. -/
theorem sum_reindex :
    (Price.reindex e H).sumCapacity = H.sumCapacity ∧
    (Price.reindex e H).averageSumCapacity = H.averageSumCapacity := by
  constructor
  · apply congrArg sSup
    ext x
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨R ∘ e, H.region_of_reindex e hR, e.sum_comp R⟩
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R ∘ e.symm, (Price.reindex e H).region_of_reindex e.symm ?_, e.symm.sum_comp R⟩
      rwa [H.reindex_symm e]
  · apply congrArg sSup
    ext x
    constructor
    · rintro ⟨R, hR, rfl⟩
      exact ⟨R ∘ e, H.averageRegion_of_reindex e hR, e.sum_comp R⟩
    · rintro ⟨R, hR, rfl⟩
      refine ⟨R ∘ e.symm, (Price.reindex e H).averageRegion_of_reindex e.symm ?_,
        e.symm.sum_comp R⟩
      rwa [H.reindex_symm e]

end Networks.ScalarIC
