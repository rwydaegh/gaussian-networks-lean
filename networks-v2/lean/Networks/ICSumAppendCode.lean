import Networks.AWGN
import Networks.CoreModel

/-! Coding and product-law facts for a separate scalar Gaussian link. -/

noncomputable section

namespace Networks.ScalarIC.Separate

open Filter MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Operational
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Deleting the auxiliary coordinate preserves the product law, including
when each remaining message alphabet is a different type. -/
theorem pi_some {α : Option ι → Type} [∀ j, MeasurableSpace (α j)]
    (μ : ∀ j, Measure (α j)) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun w : (j : Option ι) → α j => fun i => w (some i))
      (Measure.pi μ) (Measure.pi fun i => μ (some i)) := by
  have hm : Measurable (fun w : (j : Option ι) → α j => fun i => w (some i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (some i)
  refine ⟨hm, (Measure.pi_eq ?_).symm⟩
  intro s hs
  let t : (j : Option ι) → Set (α j)
    | none => Set.univ
    | some i => s i
  have he : (fun w : (j : Option ι) → α j => fun i => w (some i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ t := by
    ext w
    simp [Set.mem_pi, Option.forall, t]
  rw [Measure.map_apply hm (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
      he, Measure.pi_pi, Fintype.prod_option]
  simp [t]

/-- Joint error event on all receivers of the original channel. -/
def bad (H : ScalarIC ι) (u : ι → User n) : Set (Sample u) :=
  {w | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i}

theorem measurable_bad (H : ScalarIC ι) (u : ι → User n) : MeasurableSet (bad H u) := by
  have he : bad H u = ⋃ i, {w | (u i).decode (H.received u i w) ≠ w.1 i} := by
    ext w
    simp [bad]
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  exact (measurableSet_eq_fun ((u i).measurable_decode.comp (H.measurable_received u i))
    ((measurable_pi_apply i).comp measurable_fst)).compl

def missed (g : ℝ) (u : User n) : Set (u.M × Space n) :=
  {w | u.decode (g • u.X w.1 + w.2) ≠ w.1}

theorem measurable_missed (g : ℝ) (u : User n) : MeasurableSet (missed g u) := by
  have hx : Measurable u.X := measurable_of_finite _
  exact (measurableSet_eq_fun
    (u.measurable_decode.comp (((hx.comp measurable_fst).const_smul g).add measurable_snd))
    measurable_fst).compl

def err (g : ℝ) (u : User n) : ℝ :=
  ((Fano.uniform u.M).prod (stdGaussian (Space n))).real (missed g u)

/-- A unit-power word code for the added sender at every sufficiently
large length. This permits matching any subsequence of core lengths. -/
theorem codes {g ε : ℝ} (hg : 0 < g) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ u : User n, u.energy 1 ∧
      Real.log (1 + g^2) / 2 - ε ≤ u.rate ∧ err g u ≤ ε := by
  let r := Real.log (1 + g^2) / 2
  have hr : 0 < r := half_pos (Real.log_pos (by nlinarith))
  obtain ⟨s, hs, hs'⟩ := exists_between (show max 0 (r - ε) < r from
    max_lt hr (sub_lt_self _ he))
  have hs₀ : 0 ≤ 2*s := mul_nonneg (by norm_num) ((le_max_left _ _).trans hs.le)
  obtain ⟨N, hN⟩ := Parity.awgn_books (g := g) zero_lt_one
    (show s < Real.log (1 + g^2 * 1)/2 by simpa [r] using hs') he
  have ht := Packing.tendsto_size_rate Nat.one_pos hs₀
  simp only [Nat.mul_one, mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0)] at ht
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N,
    ht.eventually (lt_mem_nhds ((le_max_right _ _).trans_lt hs))] with n hn hnN hrate
  let A := Fin (Packing.size n 1 (2 * s))
  let : Nonempty A := Packing.size_nonempty n 1 hs₀
  have hcard : Real.log (Fintype.card A) / n ≤ s := by
    simpa only [A, Fintype.card_fin, Nat.mul_one,
      mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0)] using
        (Packing.normalized_bounds hn Nat.one_pos hs₀).2
  obtain ⟨X, D, hx, hd, he'⟩ := hN n hn hnN (id : A → A) hcard
  let u : User n := { M := A, X := X, decode := D, measurable_decode := hd }
  refine ⟨u, hx, ?_, he'⟩
  change r - ε ≤ Real.log (Fintype.card A) / n
  rw [Fintype.card_fin]
  exact le_of_lt hrate

end Networks.ScalarIC.Separate
