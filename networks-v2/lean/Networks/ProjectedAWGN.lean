import Networks.AWGN
import Networks.ProjectionBasis

/-!
Scalar Gaussian coding on a fixed subspace. An active fraction x of the
coordinates permits energy 1/x on each of them. Mapping the decoder back
to the subspace preserves its noise law and costs no additional error.
-/

noncomputable section

namespace Networks.CoreScore

open Filter Expansion Expansion.Projection
open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped Topology

/-- Single-link packing with an ordinary user as witness at every large
length. A strict rate margin absorbs rounding of the message count. -/
private theorem direct_user {p g r ε : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hcap : r < Real.log (1 + g^2 * p) / 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ c : User n,
      c.energy p ∧ r ≤ c.rate ∧ isolatedError g c ≤ ε := by
  obtain ⟨s, hrs, hs⟩ := exists_between hcap
  have hs0 : 0 ≤ 2*s := mul_nonneg (by norm_num) (hr.trans hrs.le)
  obtain ⟨N, hN⟩ := Parity.awgn_books hp hs he
  have ht := Packing.tendsto_size_rate Nat.one_pos hs0
  simp only [Nat.mul_one, mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N, ht.eventually (lt_mem_nhds hrs)]
    with n hn hNn hn'
  let A := Fin (Packing.size n 1 (2 * s))
  let : Nonempty A := Packing.size_nonempty n 1 hs0
  have hcard : Real.log (Fintype.card A) / n ≤ s := by
    simpa only [A, Fintype.card_fin, Nat.mul_one,
      mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0)] using
        (Packing.normalized_bounds hn Nat.one_pos hs0).2
  obtain ⟨X, D, hx, hd, he'⟩ := hN n hn hNn (id : A → A) hcard
  let c : User n := { M := A, X := X, decode := D, measurable_decode := hd }
  refine ⟨c, hx, ?_, he'⟩
  change r ≤ Real.log (Fintype.card A) / n
  rw [Fintype.card_fin]
  exact le_of_lt hn'

variable {d B r : ℕ}

private def embedded (E : Space (r * B) →ₗᵢ[ℝ] Space (d * B))
    (D : Space (d * B) →ₗ[ℝ] Space (r * B))
    (hD : MeasurePreserving D (stdGaussian _) (stdGaussian _))
    (u : User (r * B)) : User (d * B) where
  M := u.M
  X := E ∘ u.X
  decode := u.decode ∘ D
  measurable_decode := u.measurable_decode.comp hD.measurable

private theorem embedded_error (E : Space (r * B) →ₗᵢ[ℝ] Space (d * B))
    (D : Space (d * B) →ₗ[ℝ] Space (r * B)) (hleft : ∀ x, D (E x) = x)
    (hD : MeasurePreserving D (stdGaussian _) (stdGaussian _))
    (u : User (r * B)) (g : ℝ) :
    isolatedError g (embedded E D hD u) = isolatedError g u := by
  let S := {w : u.M × Space (r * B) | u.decode (g • u.X w.1 + w.2) ≠ w.1}
  have hm : MeasurableSet S := by
    have hu : Measurable u.X := measurable_of_finite _
    exact (measurableSet_eq_fun
      (u.measurable_decode.comp (((hu.comp measurable_fst).const_smul g).add measurable_snd))
      measurable_fst).compl
  have he := (MeasurePreserving.id (Fano.uniform u.M)).prod hD
  have hbad : {w : u.M × Space (d * B) |
      u.decode (D (g • E (u.X w.1) + w.2)) ≠ w.1} =
      Prod.map id (⇑D) ⁻¹' S := by
    ext w
    simp [S, hleft]
  change ((Fano.uniform u.M).prod (stdGaussian (Space (d * B)))).real
    {w | u.decode (D (g • E (u.X w.1) + w.2)) ≠ w.1} = _
  rw [hbad]
  exact congrArg ENNReal.toReal (he.measure_preimage hm.nullMeasurableSet)

/-- Every scalar channel restricted to an orthogonal range admits codes
at every sufficiently large repetition count. The zero-rate case includes
both a zero projector and a zero gain. -/
theorem singleProjectionCoding_of_coordinates (hc : ProjectionCoordinates) :
    SingleProjectionCoding := by
  intro d hd P g ε he
  obtain ⟨r, hrank, hcoord⟩ := hc d hd P
  by_cases ht : isolatedRate g (rank P) ≤ ε
  · filter_upwards with B
    refine ⟨silence (d * B), ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro m
      change ‖(0 : Space (d * B))‖ ^ 2 ≤ _ * (1 : ℝ)
      simp; positivity
    · intro m t
      change project P t (0 : Space (d * B)) = slice t (0 : Space (d * B))
      rw [map_zero, map_zero]
    · intro y z _
      rfl
    · exact (sub_nonpos.mpr ht).trans (User.rate_nonneg _)
    · let c := silence (d * B)
      have hempty : {w : c.M × Space (d * B) | c.decode ((g : ℝ) • c.X w.1 + w.2) ≠ w.1} =
          ∅ := Set.eq_empty_of_forall_notMem fun _ h => h (Unit.ext _ _)
      change isolatedError g c ≤ ε
      rw [isolatedError, hempty, measureReal_empty]
      exact he.le
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := Nat.eq_zero_of_le_zero h
    apply ht
    simpa [isolatedRate, hrank, hz] using he.le
  have hx : 0 < rank P := by rw [hrank]; positivity
  let R := (isolatedRate g (rank P) - ε) / rank P
  have hr0 : 0 ≤ R := div_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) hx.le
  have hcap : R < Real.log (1 + (g : ℝ)^2 * (rank P)⁻¹) / 2 := by
    unfold R
    rw [div_lt_iff₀ hx, ← div_eq_mul_inv]
    unfold isolatedRate
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (direct_user (inv_pos.mpr hx) hr0 hcap he)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N] with B hB hBN
  obtain ⟨u, hu, hur, hue⟩ := hN (r * B) (hBN.trans (Nat.le_mul_of_pos_left B hr))
  obtain ⟨E, D, hleft, hD, henc, hdec⟩ := hcoord B
  refine ⟨embedded E D hD u, ?_, ⟨?_, ?_⟩, ?_, (embedded_error E D hleft hD u g).trans_le hue⟩
  · intro m
    change ‖E (u.X m)‖ ^ 2 ≤ ((d * B : ℕ) : ℝ) * 1
    rw [E.norm_map]
    refine (hu m).trans_eq ?_
    rw [hrank, Nat.cast_mul, Nat.cast_mul]
    field_simp
  · exact fun m t => henc (u.X m) t
  · intro y z hyz
    exact congrArg u.decode (hdec y z hyz)
  · have hl := (div_le_iff₀ hx).mp hur
    refine hl.trans_eq ?_
    change Real.log (Fintype.card u.M) / (↑(r * B : ℕ) : ℝ) * rank P =
      Real.log (Fintype.card u.M) / (↑(d * B : ℕ) : ℝ)
    rw [hrank, Nat.cast_mul, Nat.cast_mul]
    field_simp

theorem singleProjectionCoding : SingleProjectionCoding :=
  singleProjectionCoding_of_coordinates projectionCoordinates

end Networks.CoreScore
