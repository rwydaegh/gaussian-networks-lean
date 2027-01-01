import Networks.PriceLowerBase
import Networks.BlockSpace
import Networks.EnumOuter

/-!
Transmit a letter of the same AWGN code in each active dimension.
The outer code corrects a fixed fraction of errors. Its construction
also bounds the sum of the symbol error probabilities at every word.
-/

noncomputable section

namespace Networks.Price.Robust

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

variable {B r : ℕ}

def risk (g : ℝ) (u : User B) (m : u.M) : ℝ :=
  (stdGaussian (Space B)).real {z | u.decode (g • u.X m + z) ≠ m}

private theorem risk_integral (g : ℝ) (u : User B) :
    (∫ m, risk g u m ∂Fano.uniform u.M) = CoreScore.isolatedError g u := by
  let S := {w : u.M × Space B | u.decode (g • u.X w.1 + w.2) ≠ w.1}
  have hm : MeasurableSet S := by
    have hu : Measurable u.X := measurable_of_finite _
    exact (measurableSet_eq_fun
      (u.measurable_decode.comp (((hu.comp measurable_fst).const_smul g).add measurable_snd))
      measurable_fst).compl
  have hi : Integrable (S.indicator (1 : u.M × Space B → ℝ))
      ((Fano.uniform u.M).prod (stdGaussian (Space B))) :=
    (integrable_const 1).indicator hm
  rw [CoreScore.isolatedError, ← integral_indicator_one hm, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  have hm' : MeasurableSet {z : Space B | u.decode (g • u.X m + z) ≠ m} :=
    (measurableSet_eq_fun
      (u.measurable_decode.comp (measurable_const.add measurable_id)) measurable_const).compl
  rw [risk, ← integral_indicator_one hm']
  rfl

private theorem uniform_mean {M : Type} [Fintype M] [Nonempty M]
    [MeasurableSpace M] [MeasurableSingletonClass M] (i : Fin r) (f : M → ℝ) :
    (∫ a : Fin r → M, f (a i) ∂Fano.uniform (Fin r → M)) = (∫ m, f m ∂Fano.uniform M) := by
  have hp := uniform_eval (M := M) i
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable]

theorem outer {t ε g : ℝ} (ht : 0 < t) (hε : 0 < ε) (hr : 0 < r)
    (u : User B) [DecidableEq u.M] (he : CoreScore.isolatedError g u ≤ t * ε / 8) :
    ∃ C : Enum.OuterBook u.M r,
      (∀ a : ↥C.words, (∑ i, risk g u (a.1 i)) ≤ r * (t * ε / 4)) ∧
      (∀ (a : ↥C.words) (y : Fin r → u.M), (hammingDist y a.1 : ℝ) ≤ t * r →
        C.decode y = a) ∧
      r * ((1 - 2 * t) * Real.log (Fintype.card u.M) - Real.log 2) - Real.log 2 ≤
        Real.log (Fintype.card ↥C.words) := by
  let f (a : Fin r → u.M) := ∑ i, risk g u (a i)
  apply Enum.outer_pack_integral f ht.le (by positivity)
    (fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  have heval (i : Fin r) :
      (∫ a : Fin r → u.M, risk g u (a i) ∂Fano.uniform (Fin r → u.M)) =
      CoreScore.isolatedError g u := by
    rw [← risk_integral]
    exact uniform_mean i (risk g u)
  unfold f
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

/-- A sum of symbol error estimates suffices. No independence of the
individual error events is needed. -/
theorem correct {Ω M : Type} [MeasurableSpace Ω] [DecidableEq M] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {t ε : ℝ} (ht : 0 < t) (hr : 0 < r)
    (C : Enum.OuterBook M r) (a : ↥C.words) (y : Ω → Fin r → M)
    (hm : ∀ i, MeasurableSet {z | y z i ≠ a.1 i})
    (hc : ∀ w, (hammingDist w a.1 : ℝ) ≤ t * r → C.decode w = a)
    (he : (∑ i, μ.real {z | y z i ≠ a.1 i}) ≤ t * r * ε) :
    μ.real {z | C.decode (y z) ≠ a} ≤ ε := by
  let E (i : Fin r) := {z | y z i ≠ a.1 i}
  let f (z : Ω) := ∑ i, (E i).indicator (1 : Ω → ℝ) z
  have hf (z : Ω) : f z = (hammingDist (y z) a.1 : ℝ) := by
    simp only [f, E, Set.indicator, hammingDist, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  have hi (i : Fin r) (_ : i ∈ Finset.univ) : Integrable ((E i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator (hm i)
  have hsub : {z | C.decode (y z) ≠ a} ⊆ {z | t * r ≤ f z} := by
    intro z hz
    change t * r ≤ f z
    rw [hf]
    exact le_of_not_ge (fun h => hz (hc _ h))
  refine (measureReal_mono hsub).trans ?_
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < t * r by positivity)
  have hn : 0 ≤ᵐ[μ] f := ae_of_all _ fun z => by
    change 0 ≤ f z
    rw [hf]
    positivity
  refine (mul_meas_ge_le_integral_of_nonneg hn (integrable_finsetSum _ hi) _).trans ?_
  unfold f
  rw [integral_finsetSum _ hi]
  exact le_trans (Finset.sum_le_sum (fun i _ => (integral_indicator_one (hm i)).le)) he

def code (u : User B) (C : Enum.OuterBook u.M r) : User (r * B) where
  M := ↥C.words
  X a := packBlock (fun i => u.X (a.1 i))
  decode y := C.decode (fun i => u.decode (splitBlock i y))
  measurable_decode := C.measurable_decode.comp
    (Measurable.of_eval fun i => u.measurable_decode.comp (measurable_splitBlock i))

theorem power (u : User B) (C : Enum.OuterBook u.M r) {P : ℝ} (hu : u.energy P)
    (m : (code u C).M) : ‖(code u C).X m‖ ^ 2 ≤ (r : ℝ) * (B * P) := by
  change ‖packBlock (fun i => u.X (m.1 i))‖ ^ 2 ≤ _
  rw [norm_flatten_sq]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu (m.1 i))

end Networks.Price.Robust
