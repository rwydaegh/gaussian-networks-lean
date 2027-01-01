import Networks.EnumWitness
import Networks.EnumMassPaths
import Networks.EnumRatesCompose

/-! The disjoint path boxes give a lower bound on success. A strict
comparison with this bound certifies an operational rate. -/

noncomputable section

namespace Networks.Enum

open MeasureTheory

variable {ι : Type} [Fintype ι] {n N m : ℕ} {H : FullRelayChannel ι}
    {p : Fin N → Path ι n}

theorem witness_error (v : Valid H m p) :
    ∃ c : RelayCode ι n, c.peak ∧ Fintype.card c.M = m ∧ H.error c ≤ 1 - mass m p := by
  obtain ⟨c, hp, e, hc⟩ := witness v
  refine ⟨c, hp, (Fintype.card_congr e).trans (Fintype.card_fin m), ?_⟩
  let S := {w : c.Sample | Covered p (fun x => (e x).val) w}
  have hs : MeasurableSet S := measurable_covered p c _
  have hm : c.law.real S = mass m p := covered_mass v c e
  rw [← hm, ← probReal_univ (μ := c.law), ← measureReal_compl hs]
  exact measureReal_mono fun w hw h => hw (hc w h)

theorem achievable_of_valid (v : Valid H m p) {t y : ℝ} (ht : 1 - mass m p < t)
    (hy : 0 ≤ y) (h : y ≤ certRate m n t) : H.achievable (y * Real.log 2) := by
  obtain ⟨c, hp, hm, he⟩ := witness_error v
  exact achievable_of_le_certRate H c (H.toRelayChannel.average_of_peak c hp)
    (he.trans_lt ht) hy (by rwa [hm])

end Networks.Enum

#print axioms Networks.Enum.achievable_of_valid
