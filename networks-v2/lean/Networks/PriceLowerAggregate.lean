import Networks.PriceLowerBase

/-!
For fixed coordinate systems and robust scalar codes, the projected
interference is a deterministic shift after conditioning on all messages.
Its norm bound holds on every message tuple. Averaging over the messages
and summing the receiver errors then controls the joint error.
-/

noncomputable section

namespace Networks.Price

open Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {d B n r : ℕ}

private def embedUser (C : Coordinates d B r) (u : User (r * B)) : User (d * B) where
  M := u.M
  X := C.enc ∘ u.X
  decode := u.decode ∘ C.dec
  measurable_decode := u.measurable_decode.comp C.noise.measurable

private theorem joint_le_of_pointwise (H : ScalarIC ι) (v : ι → User n) {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ (m : ScalarIC.Messages v) i, (stdGaussian (Space n)).real
      {z | (v i).decode (H.signal (fun j => (v j).X (m j)) i + z) ≠ m i} ≤ α) :
    H.jointError v ≤ Fintype.card ι * α := by
  let bad (i : ι) := {w : ScalarIC.Sample v | (v i).decode (H.received v i w) ≠ w.1 i}
  have hm (i : ι) : MeasurableSet (bad i) :=
    (measurableSet_eq_fun ((v i).measurable_decode.comp (H.measurable_received v i))
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hb (i : ι) : (ScalarIC.law v).real (bad i) ≤ α := by
    apply (ENNReal.ofReal_le_ofReal_iff hα).mp
    rw [ofReal_measureReal, ScalarIC.law, Measure.prod_apply (hm i)]
    calc
      _ ≤ ∫⁻ _ : ScalarIC.Messages v, ENNReal.ofReal α ∂ScalarIC.messages v := by
        apply lintegral_mono
        intro m
        let A := {z : Space n | (v i).decode (H.signal (fun j => (v j).X (m j)) i + z) ≠ m i}
        have hA : MeasurableSet A := (measurableSet_eq_fun
          ((v i).measurable_decode.comp (measurable_const.add measurable_id)) measurable_const).compl
        change (Measure.pi (fun _ : ι => stdGaussian (Space n))) (Function.eval i ⁻¹' A) ≤ _
        rw [(measurePreserving_eval _ i).measure_preimage hA.nullMeasurableSet,
          ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (h m i)
      _ = _ := by simp
  rw [ScalarIC.jointError, Set.ofPred_exists]
  exact (measureReal_iUnion_fintype_le bad).trans
    ((Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp [nsmul_eq_mul]))

private theorem cancel_price {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x * (a / (x + 1)) ≤ a := by
  have hs : 0 ≤ a / (x + 1) := by positivity
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs).trans_eq
    (mul_div_cancel₀ a (by positivity))

private theorem shift_bound (H : ScalarIC ι) (r : ι → ℕ) (C : ∀ i, Coordinates d B (r i))
    (y : ∀ i, Space (r i * B)) (hy : ∀ i, ‖y i‖ ^ 2 ≤ ((d * B : ℕ) : ℝ))
    (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ j, i ≠ j → H.gain i j ≠ 0 → ∀ u,
      ‖(C i).dec ((C j).enc u)‖ ≤ (Real.sqrt δ / ((Fintype.card ι : ℝ) + 1) /
        (|(H.gain i j : ℝ)| + 1)) * ‖u‖) :
    ∃ w : Space (r i * B), ‖w‖ ^ 2 ≤ δ * (d * B : ℕ) ∧ ∀ z : Space (d * B),
      (C i).dec (H.signal (fun j => (C j).enc (y j)) i + z) =
        (H.gain i i : ℝ) • y i + (w + (C i).dec z) := by
  classical
  let a := Real.sqrt δ / ((Fintype.card ι : ℝ) + 1)
  have ha : 0 ≤ a := by unfold a; positivity
  let R := Real.sqrt (d * B : ℕ)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let f (j : ι) := (H.gain i j : ℝ) • (C i).dec ((C j).enc (y j))
  let S := Finset.univ.erase i
  have hf (j : ι) (hj : j ∈ S) : ‖f j‖ ≤ a * R := by
    by_cases h : H.gain i j = 0
    · simpa [f, h] using mul_nonneg ha hR
    have hu := hbound j (Finset.mem_erase.mp hj).1.symm h (y j)
    have hnorm : ‖y j‖ ≤ R := Real.le_sqrt_of_sq_le (hy j)
    rw [show f j = _ from rfl, norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (cancel_price ha (abs_nonneg _)) hnorm (norm_nonneg _) ha
  have hs : ‖∑ j ∈ S, f j‖ ≤ Real.sqrt δ * R := calc
    _ ≤ ∑ _j ∈ S, a * R := (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ ≤ ∑ _j : ι, a * R := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg ha hR)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cancel_price (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hR
  refine ⟨∑ j ∈ S, f j, ?_, ?_⟩
  · have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mpr hs
    rw [mul_pow, Real.sq_sqrt hδ.le, show R ^ 2 = ((d * B : ℕ) : ℝ) from
      Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact hh
  · intro z
    rw [map_add, ScalarIC.signal, map_sum]
    simp only [map_smul]
    change (∑ j, f j) + _ = _
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), add_assoc]
    simp only [f, Coordinates.left, S]

/-- Every robust scalar user is transmitted isometrically on its
own directions. The decoder sees standard noise and a permitted shift. -/
theorem aggregate (H : ScalarIC ι) (hunit : ∀ i, H.power i = 1) (x : ι → ℝ)
    {ε α : ℝ} (hα : 0 < α) (hε : Fintype.card ι * α ≤ ε) {d B : ℕ}
    (r : ι → ℕ) (C : ∀ i, Coordinates d B (r i)) (δ : ι → ℝ)
    (U : ∀ i, RobustCode (H.gain i i) (x i) α (δ i) d (r i) B)
    (hbound : ∀ i j, i ≠ j → H.gain i j ≠ 0 → ∀ u,
      ‖(C i).dec ((C j).enc u)‖ ≤ (Real.sqrt (δ i) / ((Fintype.card ι : ℝ) + 1) /
        (|(H.gain i j : ℝ)| + 1)) * ‖u‖)
    (hδ : ∀ i, 0 < δ i) :
    ∃ v : ι → User (d * B), (∀ i, (v i).energy (H.power i : ℝ)) ∧
      (∀ i, CoreScore.isolatedRate (H.gain i i) (x i) - α ≤ (v i).rate) ∧ H.jointError v ≤ ε := by
  let v := fun i => embedUser (C i) (U i).user
  refine ⟨v, ?_, fun i => (U i).rate, ?_⟩
  · intro i m
    change ‖(C i).enc ((U i).user.X m)‖ ^ 2 ≤ _
    rw [(C i).enc.norm_map, hunit, Rat.cast_one, mul_one]
    exact (U i).power m
  · refine (joint_le_of_pointwise H v hα.le ?_).trans hε
    intro m i
    let y := fun j => (U j).user.X (m j)
    obtain ⟨w, hw, he⟩ := shift_bound H r C y (fun j => (U j).power (m j)) i (hδ i) (hbound i)
    let A := {z : Space (r i * B) |
      (U i).user.decode ((H.gain i i : ℝ) • y i + (w + z)) ≠ m i}
    have hm : MeasurableSet A := (measurableSet_eq_fun ((U i).user.measurable_decode.comp
      (measurable_const.add (measurable_const.add measurable_id))) measurable_const).compl
    have hpre : {z : Space (d * B) | (v i).decode
        (H.signal (fun j => (v j).X (m j)) i + z) ≠ m i} = (C i).dec ⁻¹' A := by
      ext z
      change ((U i).user.decode ((C i).dec (H.signal (fun j => (C j).enc (y j)) i + z)) ≠ m i) ↔ _
      rw [he]
      rfl
    rw [hpre, (C i).noise.measureReal_preimage hm.nullMeasurableSet]
    exact (U i).error (m i) w hw

end Networks.Price
