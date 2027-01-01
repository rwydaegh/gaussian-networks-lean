import Networks.ICSumAppendCode
import Networks.ICSumBase

/-! Marginalization of the additional Gaussian link at a fixed block length. -/

noncomputable section

namespace Networks.ScalarIC

open Filter MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Operational

variable {ι : Type} [Fintype ι] {n : ℕ}

namespace Separate

variable (H : ScalarIC ι) (g : ℚ) (u : Option ι → User n)

def core (w : Sample u) : Sample (fun i => u (some i)) :=
  (fun i => w.1 (some i), fun i => w.2 (some i))

def link (w : Sample u) : (u none).M × Space n := (w.1 none, w.2 none)

theorem core_law : MeasurePreserving (core u) (law u) (law fun i => u (some i)) :=
  (pi_some (fun j => Fano.uniform (u j).M)).prod
    (pi_some (fun _ : Option ι => stdGaussian (Space n)))

theorem link_law : MeasurePreserving (link u) (law u)
    ((Fano.uniform (u none).M).prod (stdGaussian (Space n))) :=
  (measurePreserving_eval _ none).prod (measurePreserving_eval _ none)

theorem some_received (i : ι) (w : Sample u) :
    (H.adjoin g).received u (some i) w =
      H.received (fun j => u (some j)) i (core u w) := by
  simp [received, signal, Fintype.sum_option, adjoin, core]

theorem none_received (w : Sample u) :
    (H.adjoin g).received u none w = (g : ℝ) • (u none).X (w.1 none) + w.2 none := by
  simp [received, signal, Fintype.sum_option, adjoin]

/-- Crucially the core error is one joint event. Restriction does not
replace it by the sum of its individual receiver error probabilities. -/
theorem adjoin_bad :
    bad (H.adjoin g) u =
      (core u ⁻¹' bad H (fun j => u (some j))) ∪ (link u ⁻¹' missed g (u none)) := by
  ext w
  constructor
  · rintro ⟨_ | i, hi⟩
    · rw [none_received] at hi
      exact Or.inr hi
    · rw [some_received] at hi
      exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · refine ⟨some i, ?_⟩
      rw [some_received]
      exact hi
    · refine ⟨none, ?_⟩
      rw [none_received]
      exact hi

theorem error_bounds :
    H.jointError (fun j => u (some j)) ≤ (H.adjoin g).jointError u ∧
    (H.adjoin g).jointError u ≤ H.jointError (fun j => u (some j)) + err g (u none) := by
  have hc : (law u).real (core u ⁻¹' bad H (fun j => u (some j))) =
      H.jointError (fun j => u (some j)) :=
    congrArg ENNReal.toReal ((core_law u).measure_preimage
      (measurable_bad H (fun j => u (some j))).nullMeasurableSet)
  have hl : (law u).real (link u ⁻¹' missed g (u none)) = err g (u none) :=
    congrArg ENNReal.toReal ((link_law u).measure_preimage
      (measurable_missed g (u none)).nullMeasurableSet)
  change _ ≤ (law u).real (bad (H.adjoin g) u) ∧ (law u).real (bad (H.adjoin g) u) ≤ _
  rw [adjoin_bad, ← hc, ← hl]
  exact ⟨measureReal_mono Set.subset_union_left, measureReal_union_le _ _⟩

theorem restrict_power (hp : (H.adjoin g).average (messages u) (fun j => (u j).X)) :
    H.average (messages (fun i => u (some i))) (fun j => (u (some j)).X) := by
  classical
  intro i
  refine ⟨Integrable.of_finite, ?_⟩
  have hb := (hp (some i)).2
  rw [expected_energy_eq u (some i)] at hb
  rw [expected_energy_eq (fun j => u (some j)) i]
  exact hb

end Separate

/-- An expected-power code on the enlarged channel restricts to a code
for the original users at exactly the same rates. -/
theorem adjoin_restrict (H : ScalarIC ι) (g : ℚ) {R : Option ι → ℝ}
    (hR : R ∈ (H.adjoin g).averageRegion) :
    (fun i => R (some i)) ∈ H.averageRegion := by
  refine ⟨fun i => hR.1 (some i), fun ε he N => ?_⟩
  obtain ⟨m, hm, hN, u, hp, hr, herr⟩ := hR.2 ε he N
  exact ⟨m, hm, hN, (fun j => u (some j)), Separate.restrict_power H g u hp,
    fun j => hr (some j), (Separate.error_bounds H g u).1.trans herr⟩

/-- At every achievable core vector the independent link contributes its
entire point-to-point capacity, using per-word energy ceilings. -/
theorem adjoin_mem (H : ScalarIC ι) (g : ℚ) (hg : 0 < g) {R : ι → ℝ} (hR : R ∈ H.region) :
    (fun i => i.elim (Real.log (1 + (g:ℝ)^2) / 2) R) ∈ (H.adjoin g).region := by
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  refine ⟨?_, fun ε he N => ?_⟩
  · rintro (_ | i)
    · exact div_nonneg (Real.log_nonneg (by nlinarith : 1 ≤ 1 + (g:ℝ)^2)) (by norm_num)
    · exact hR.1 i
  obtain ⟨D,hD⟩ := eventually_atTop.1 (Separate.codes hg' (half_pos he))
  obtain ⟨m,hm,hmax,u,hp,hr,herr⟩ := hR.2 _ (half_pos he) (max N D)
  obtain ⟨v,hv,hvr,hve⟩ := hD m ((le_max_right _ _).trans hmax)
  let c : Option ι → User m := fun i => i.elim v u
  refine ⟨m, hm, (le_max_left _ _).trans hmax, c, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · change v.energy ((1:ℚ):ℝ)
      rwa [Rat.cast_one]
    · exact hp i
  · rintro (_ | i)
    · exact (sub_le_sub_left (half_le_self he.le) _).trans hvr
    · exact (sub_le_sub_left (half_le_self he.le) _).trans (hr i)
  · exact (Separate.error_bounds H g c).2.trans
      ((add_le_add herr hve).trans_eq (add_halves ε))

end Networks.ScalarIC
