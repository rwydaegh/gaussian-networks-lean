import Networks.ICSumCodingBook
import Networks.ICSumCodingNoise
import Networks.ICSumCodingLLN

/-!
A finite inner code gives an achievable vector for the scalar interference
channel. This version uses Hamming correction and pays one bit per inner
block and a fraction of each rate proportional to the joint error.
All senders satisfy a separate energy ceiling on every outer word.
-/

noncomputable section

namespace Networks

open Letters.Channel Letters.Operational MeasureTheory Filter
open scoped Classical Topology

namespace ICSumCoding

variable {ι : Type} [Fintype ι] {n B : ℕ} (H : ScalarIC ι) (u : ι → User n)
  (C : (i : ι) → Enum.OuterBook (u i).M B) (d : Fin B → ScalarIC.Messages u)

theorem error_le {t : ℝ}
    (hc : ∀ i (a : ↥(C i).words) (y : Fin B → (u i).M),
      (hammingDist y a.val : ℝ) ≤ t * B → (C i).decode y = a) :
    H.jointError (concat H u C d) ≤
      (∑ x : (i : ι) → ↥(C i).words, badProb H u t (shifted u C d x)) /
        (Fintype.card ((i : ι) → ↥(C i).words) : ℝ) := by
  rw [jointError_blocks (B := B) (n := n)]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
  intro x _
  refine measureReal_mono ?_
  rintro z ⟨i, hi⟩
  by_contra h
  obtain ⟨hp, he⟩ := not_or.mp h
  exact hi (concat_correct H u C d x z hc
    (fun j => le_of_not_gt fun hj => hp ⟨j,hj⟩) (le_of_not_gt he) i)

end ICSumCoding

namespace ScalarIC

open ICSumCoding

/-- An operational lower bound for an arbitrary finite inner code with
strict mean-power slack. The deterministic outer books attain all rates
simultaneously, with vanishing average joint error. -/
theorem finite_inner {ι : Type} [Fintype ι] (H : ScalarIC ι) {n : ℕ} (hn : 0 < n)
    (u : ι → User n) {t : ℝ} (he : H.jointError u < t)
    (hp : ∀ i, (∫ w, ‖(u i).X (w i)‖ ^ 2 ∂messages u) < n * (H.power i : ℝ)) :
    (fun i => max 0 (((1 - 2*t) * Real.log (Fintype.card (u i).M) - Real.log 2) / n)) ∈
      H.region := by
  refine ⟨fun _ => le_max_left _ _, ?_⟩
  intro ε hε N
  have ht : 0 ≤ t := (show 0 ≤ H.jointError u from ENNReal.toReal_nonneg).trans he.le
  have hbad := (bad_tendsto H u he hp).eventually (gt_mem_nhds hε)
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.log 2 / ε)
  obtain ⟨B,hB,hN,hL',he'⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop N).and ((eventually_ge_atTop L).and hbad))).exists
  have hb : Real.log 2 / ε < (B : ℝ) := hL.trans_le (Nat.cast_le.mpr hL')
  obtain ⟨C,hc,hr⟩ := books u B ht
  obtain ⟨d,hd⟩ := exists_shift u C (badProb H u t)
  exact ⟨B*n, Nat.mul_pos hB hn, hN.trans (Nat.le_mul_of_pos_right _ hn),
    concat H u C d, concat_energy H u C d, concat_rate H u C d hn hB hε hb hr,
    (ICSumCoding.error_le H u C d hc).trans (hd.trans (le_of_lt he'))⟩

end ScalarIC
end Networks
