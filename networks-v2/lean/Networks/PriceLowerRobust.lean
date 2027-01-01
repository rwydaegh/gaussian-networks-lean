import Networks.PriceLowerRobustOuter
import Networks.PriceLowerInner
import Networks.PriceLowerShift

/-!
Robust projected AWGN coding. A small energy budget for an arbitrary
deterministic shift gives a small expected fraction of wrong symbol
decisions. Both the budget and the code work for every message.
-/

noncomputable section

namespace Networks.Price

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory Filter

namespace Robust

variable {B r : ℕ} {t g ε K : ℝ}

private theorem split_norm (w : Space (r * B)) : ∑ i : Fin r, ‖splitBlock i w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [← norm_flatten_sq]
  exact congrArg (fun z => ‖z‖ ^ 2) (packBlock_splitBlock w)

private theorem noise_block (i : Fin r) :
    MeasurePreserving (splitBlock (n := B) i) (stdGaussian (Space (r * B)))
      (stdGaussian (Space B)) :=
  (measurePreserving_eval _ i).comp measurePreserving_splitBlock

theorem error (u : User B) [DecidableEq u.M] (C : Enum.OuterBook u.M r)
    (ht : 0 < t) (hr : 0 < r)
    (hs : ∀ S : Set (Space B), MeasurableSet S → ∀ w : Space B,
      (stdGaussian (Space B)).real {z | w + z ∈ S} ≤
        (stdGaussian (Space B)).real S + t * ε / 4 + K * ‖w‖ ^ 2)
    (a : ↥C.words) (ha : (∑ i, risk g u (a.1 i)) ≤ r * (t * ε / 4))
    (hc : ∀ y, (hammingDist y a.1 : ℝ) ≤ t * r → C.decode y = a)
    (w : Space (r * B)) (hw : K * ‖w‖ ^ 2 ≤ r * (t * ε / 2)) :
    (stdGaussian (Space (r * B))).real
      {z | (code u C).decode (g • (code u C).X a + (w + z)) ≠ a} ≤ ε := by
  let y (z : Space (r * B)) (i : Fin r) :=
    u.decode (g • u.X (a.1 i) + (splitBlock i w + splitBlock i z))
  have hy (z : Space (r * B)) :
      (code u C).decode (g • (code u C).X a + (w + z)) = C.decode (y z) := by
    simp only [code, map_add, map_smul, splitBlock_packBlock, y]
  simp_rw [hy]
  have hm (i : Fin r) : MeasurableSet {z | y z i ≠ a.1 i} :=
    (measurableSet_eq_fun
      (u.measurable_decode.comp (measurable_const.add
        (measurable_const.add (measurable_splitBlock i)))) measurable_const).compl
  apply correct _ ht hr C a y hm hc
  have hb (i : Fin r) : (stdGaussian (Space (r * B))).real {z | y z i ≠ a.1 i} ≤
      risk g u (a.1 i) + t * ε / 4 + K * ‖splitBlock i w‖ ^ 2 := by
    let S := {z : Space B | u.decode (g • u.X (a.1 i) + z) ≠ a.1 i}
    have hS : MeasurableSet S :=
      (measurableSet_eq_fun
        (u.measurable_decode.comp (measurable_const.add measurable_id)) measurable_const).compl
    have hW : MeasurableSet {z | splitBlock i w + z ∈ S} :=
      hS.preimage (measurable_const.add measurable_id)
    exact (congrArg ENNReal.toReal
      ((noise_block i).measure_preimage hW.nullMeasurableSet)).trans_le (hs S hS (splitBlock i w))
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, split_norm]
  linarith only [ha, hw]

end Robust

private theorem budget {K x t ε δ : ℝ} {d r B : ℕ}
    (hK : 0 ≤ K) (ht : 0 < t) (hε : 0 < ε) (hd : 0 < d)
    (hx : x / 2 ≤ (r : ℝ) / d) (hδ : 0 < δ)
    (hb : δ ≤ x / 2 * (t * ε / 2) / (K * (B : ℝ) + 1))
    (w : Space (r * B)) (hw : ‖w‖ ^ 2 ≤ δ * (d * B : ℕ)) :
    K * ‖w‖ ^ 2 ≤ (r : ℝ) * (t * ε / 2) := by
  have hh := (le_div_iff₀ (by positivity : 0 < K * (B : ℝ) + 1)).mp hb
  have hf := (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mp hx
  calc
    _ ≤ K * (δ * (d * B : ℕ)) := mul_le_mul_of_nonneg_left hw hK
    _ = δ * (K * (B : ℝ)) * d := by rw [Nat.cast_mul]; ring
    _ ≤ δ * (K * (B : ℝ) + 1) * d := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ ≤ x / 2 * (t * ε / 2) * d := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg d)
    _ = x / 2 * d * (t * ε / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)

/-- Choose the inner code and a shift allowance before seeing the active
and ambient dimensions. The decoder then works against every shift of
the prescribed energy, at every message in its outer book. -/
theorem robustCoding : RobustCoding := by
  classical
  intro g x ε hg hx hε
  filter_upwards [robust_inner hg hx hε] with B hB
  obtain ⟨t,P,δ,ht,hδ,u,hpow,he,hB⟩ := hB
  obtain ⟨K,hK,hs⟩ := gaussian_shift (B := B) (show 0 < t * ε / 4 by positivity)
  let a := min δ (x / 2 * (t * ε / 2) / (K * (B : ℝ) + 1))
  have ha : 0 < a := lt_min hδ (by positivity)
  refine ⟨a, ha, ?_⟩
  intro d r hd hclose
  obtain ⟨hr, hfrac, henergy, hrate⟩ := hB d r hd (hclose.trans_le (min_le_left _ _))
  obtain ⟨C,hC,hcorrect,hsize⟩ := Robust.outer ht hε hr u he
  refine ⟨Robust.code u C, ?_, ?_, ?_⟩
  · intro m
    exact (Robust.power u C hpow m).trans henergy
  · exact hrate.trans (div_le_div_of_nonneg_right hsize (Nat.cast_nonneg _))
  · intro m w hw
    exact Robust.error u C ht hr hs m (hC m) (hcorrect m) w
      (budget hK ht hε hd hfrac ha (min_le_right _ _) w hw)

end Networks.Price

