import Networks.EnumComposeSuccess
import Networks.EnumLLNRelay
import Networks.EnumOuter

/-!
A finite code with expected unit powers gives an explicit lower bound
on operational rates with a power ceiling on every trajectory. The proof
uses random inner words to select a large set of good words, followed by
a deterministic Hamming packing. Only first moments are used for energy.
-/

noncomputable section

namespace Networks.Enum

open MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {n B : ℕ} (H : FullRelayChannel ι) (c : RelayCode ι n)

/-- Failure of any one of the nominal block tests. -/
def exceptional (t : ℝ) (a : Fin B → c.M) : Set (Fin B → Noise ι n) :=
  {z | ∃ i, EnumLLN.r n t i * (B : ℝ) < ∑ b, EnumLLN.g H c i (a b, z b)}

theorem exceptional_measurable (t : ℝ) (a : Fin B → c.M) :
    MeasurableSet (exceptional H c t a) := by
  unfold exceptional
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (Finset.measurable_fun_sum _ fun b _ =>
      (EnumLLN.hm H c i).comp (measurable_const.prodMk (measurable_pi_apply b)))

theorem error_count [DecidableEq c.M] (a : Fin B → c.M) (z : Fin B → Noise ι n) :
    (hammingDist (estimates H c a z) a : ℝ) =
      ∑ b, EnumLLN.g H c none (a b, z b) := by
  classical
  simp only [EnumLLN.g, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    Finset.sum_boole, hammingDist, estimates]
  congr 2

/-- Every selected message has a small conditional probability of an
exceptional noise. The outer decoder corrects all other noise patterns. -/
theorem error_le_of_pack [DecidableEq c.M] (C : OuterBook c.M B) {t ε : ℝ}
    (hp : ∀ a : ↥C.words,
      (Measure.pi (fun _ : Fin B => noiseLaw ι n)).real (exceptional H c t a.1) ≤ ε)
    (hd : ∀ (a : ↥C.words) (y : Fin B → c.M),
      (hammingDist y a.1 : ℝ) ≤ t * B → C.decode y = a) :
    H.error (compose c C) ≤ ε := by
  refine compose_error_le H c C (exceptional H c t) (exceptional_measurable H c t) hp ?_ ?_ ?_
  · intro a z hz
    exact le_of_not_gt fun h => hz ⟨some none, h⟩
  · intro a z hz i
    exact le_of_not_gt fun h => hz ⟨some (some i), h⟩
  · intro a z hz
    apply hd
    rw [error_count]
    exact le_of_not_gt fun h => hz ⟨none, h⟩

/-- A fixed inner code suffices. There is one silent use per block,
one bit per block for the crude Hamming ball bound, and a fractional
loss from correcting up to a fraction `t` of erroneous estimates. -/
theorem achievable_of_average {t R : ℝ} (hc : H.average c) (ht : H.error c < t) (hR : 0 ≤ R)
    (h : R * ((n : ℝ) + 1) ≤ (1 - 2 * t) * Real.log (Fintype.card c.M) - Real.log 2) :
    H.achievable R := by
  classical
  refine ⟨hR, ?_⟩
  intro ε hε N
  let f (k : ℕ) (a : Fin k → c.M) :=
    (Measure.pi (fun _ : Fin k => noiseLaw ι n)).real (exceptional H c t a)
  have hcvg : Tendsto (fun k : ℕ =>
      (∑ a, f k a) / (Fintype.card (Fin k → c.M) : ℝ)) atTop (𝓝 0) :=
    EnumLLN.upper_relay H c hc ht
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.log 2 / ε)
  obtain ⟨B, hm, hBN, hBL, hB⟩ := ((hcvg.eventually (gt_mem_nhds (half_pos hε))).and
    ((eventually_ge_atTop N).and ((eventually_ge_atTop L).and (eventually_gt_atTop 0)))).exists
  have ht0 : 0 ≤ t := le_trans (show 0 ≤ H.error c from ENNReal.toReal_nonneg) ht.le
  obtain ⟨C, hp, hd, hs⟩ := outer_pack (f B) ht0 hε (fun _ => ENNReal.toReal_nonneg) hm.le
  have hlen : B ≤ B * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨B * (n + 1), hB.trans_le hlen, hBN.trans hlen, compose c C, compose_peak c C, ?_,
    error_le_of_pack H c C hp hd⟩
  rw [compose_rate, le_div_iff₀ (by positivity)]
  have hb : (L : ℝ) ≤ B := by exact_mod_cast hBL
  have hl := (div_lt_iff₀ hε).mp (hL.trans_le hb)
  have hu := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  have hd' : 0 ≤ ε * B * n := by positivity
  linarith only [hs, hl, hu, hd']

end Networks.Enum

#print axioms Networks.Enum.achievable_of_average
