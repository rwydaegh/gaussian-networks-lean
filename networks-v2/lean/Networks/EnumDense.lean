import Networks.EnumRound
import Networks.EnumBox
import Networks.EnumCompactExists
import Networks.EnumMassPaths

/-!
Every successful compact set admits a rational certificate. Quantization
precisions are chosen in reverse order of time. The noise grid comes last.
Thus every separation needed by the destination and by any later
relay decision survives all perturbations of its available history.
-/
noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {ι : Type} [Fintype ι] {n : ℕ} {H : FullRelayChannel ι} {c : RelayCode ι n}

omit [Fintype ι] in
private theorem continuous_noise [TopologicalSpace c.M] (j : Option ι × Fin n) :
    Continuous (fun w : c.Sample => noise w j.1 j.2) := by
  obtain ⟨i,t⟩ := j
  have ht := (EuclideanSpace.proj t : Space n →L[ℝ] ℝ).continuous
  cases i with
  | none => exact ht.comp continuous_snd
  | some i => exact ht.comp ((continuous_apply i).comp continuous_fst.snd)

set_option maxHeartbeats 1000000 in
theorem GoodCompact.certificate [TopologicalSpace c.M] [DiscreteTopology c.M]
    {K : Set c.Sample} (h : GoodCompact H c K) (hp : c.peak) :
    ∃ (N : ℕ) (p : Fin N → Path ι n), Valid H (Fintype.card c.M) p ∧
      ∀ w ∈ K, Covered p (fun x => (Fintype.equivFin c.M x).val) w := by
  obtain ⟨d, δ, hd, hδ, hrelay, hsink⟩ := h.margins
  have hg := normBound_pos H
  obtain ⟨k, hk⟩ := pick_precision (fun t l => d t l / 4 / normBound H)
    (fun t l => by have := hd t l; positivity) (δ / 4 / normBound H) (by positivity)
  obtain ⟨r, hr, hrd⟩ := finite_margin (fun t => d t (k t) / 4)
    (fun t => by have := hd t (k t); positivity)
  obtain ⟨N, w, lo, hi, hw, hmem, hwid, hcov, hdis⟩ :=
    grid_cover_fin (fun x : c.Sample => x.1.1) (fun x (j : Option ι × Fin n) => noise x j.1 j.2)
      (continuous_noise (c := c)) h.compact (lt_min hr (by positivity : 0 < δ / 4))
  let p (a : Fin N) := roundPath H c k (w a) (lo a) (hi a)
  have he (a b : Fin N) : (p a).msg = (p b).msg ↔ (w a).1.1 = (w b).1.1 :=
    Fin.ext_iff.symm.trans (Fintype.equivFin c.M).injective.eq_iff
  refine ⟨N, p, ⟨Fintype.card_pos, fun a => (Fintype.equivFin c.M (w a).1.1).isLt,
    fun a i => round_energy hp i, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab t
    change q (k t) (c.send (w a).1.1 t) = q (k t) (c.send (w b).1.1 t)
    rw [(he a b).mp hab]
  · intro a b hne hab
    obtain ⟨⟨i,t⟩, ht⟩ := hdis a b hne ((he a b).mp hab)
    exact ⟨i, t, ht⟩
  · intro a b i t hne
    obtain ⟨s, hs, hgap⟩ := hrelay t (k t) i (w a) (hw a) (w b) (hw b) hne
    have hu (a : Fin N) : (hi a (some i,s) : ℝ) - lo a (some i,s) ≤ d t (k t) / 4 :=
      (hwid a _).le.trans ((min_le_left _ _).trans (hrd t))
    refine ⟨s, hs, sep_of_margin hgap (hmem a (some i,s)) (hmem b (some i,s))
      (hu a) (hu b) ?_ ?_⟩
    · exact round_error (c := c) (w := w a) (some i) s ((hk s).2 t hs)
    · exact round_error (c := c) (w := w b) (some i) s ((hk s).2 t hs)
  · intro a b hne
    obtain ⟨s, hgap⟩ := hsink (w a) (hw a) (w b) (hw b) (mt (he a b).mpr hne)
    have hu (a : Fin N) : (hi a (none,s) : ℝ) - lo a (none,s) ≤ δ / 4 :=
      (hwid a _).le.trans (min_le_right _ _)
    refine ⟨s, sep_of_margin hgap (hmem a (none,s)) (hmem b (none,s))
      (hu a) (hu b) ?_ ?_⟩
    · exact round_error (c := c) (w := w a) none s (hk s).1
    · exact round_error (c := c) (w := w b) none s (hk s).1
  · intro x hx
    obtain ⟨a, ha, hz⟩ := hcov x hx
    exact ⟨a, congrArg (fun m => (Fintype.equivFin c.M m).val) ha, fun i t => hz (i,t)⟩

/-- Finite certificates can certify any strict upper bound on the error
of the original peak code, with the same length and alphabet size. -/
theorem valid_of_error_lt (hp : c.peak) {t : ℝ} (ht : H.error c < t) :
    ∃ (N : ℕ) (p : Fin N → Path ι n), Valid H (Fintype.card c.M) p ∧
      1 - t < mass (Fintype.card c.M) p := by
  let : TopologicalSpace c.M := ⊥
  let : DiscreteTopology c.M := ⟨rfl⟩
  obtain ⟨K, hK, hμ⟩ := good_compact H c _ (half_pos (sub_pos.mpr ht))
  obtain ⟨N,p,v,hcov⟩ := hK.certificate hp
  refine ⟨N,p,v,?_⟩
  rw [← covered_mass v c (Fintype.equivFin c.M)]
  exact lt_of_lt_of_le (by linarith : 1 - t < c.law.real K)
    (measureReal_mono (fun w hw => hcov w hw))

end Networks.Enum
