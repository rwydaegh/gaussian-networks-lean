import Networks.HeatAverageDefs
import Networks.LupinDiscrete

/-! Averaging the physical energy prices over classes restores the original budgets. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Expansion.Projection MeasureTheory Letters.Channel

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private def normalizedPrice (l : Links) (p : V → DraftPower) (x : V → ℝ)
    (i : V × Bool) : ℝ :=
  physicalPrice l p x i * (if i.2 then draftPowerB l (p i.1) else draftPowerA l (p i.1))

omit [Fintype V] [DecidableEq V] in
private theorem normalizedPrice_nonneg (l : Links) (p : V → DraftPower) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (i : V × Bool) :
    0 ≤ normalizedPrice l p x i := by
  have hr := physicalR_pos l
  have h := hx i.1
  have h' := sub_pos.mpr (hx' i.1)
  unfold normalizedPrice physicalPrice
  split <;> simp only [draftPriceA, draftPriceB, draftFirstSNR, draftSecondSNR,
    draftPowerA, draftPowerB] <;> positivity

omit [DecidableEq V] in
private theorem reward_eq_contact_add_prices {n : ℕ} (E : Finset (V × V)) (l : Links)
    (p : V → DraftPower) (x : V → ℝ) (κ : ℝ) (P : V → Assignment (Fin n)) :
    reward E l p x κ P = contactReward E l p x κ P + ∑ i, normalizedPrice l p x i := by
  rw [Fintype.sum_prod_type]
  simp only [reward, contactReward, draftPair, normalizedPrice, physicalPrice, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib]
  ring

private theorem weighted_best {C : Type} [Fintype C] (w v : C → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j = 1) : ∃ j, (∑ i, w i * v i) ≤ v j := by
  classical
  have hn : Nonempty C := by
    by_contra h
    have : IsEmpty C := not_nonempty_iff.mp h
    simp at hs
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨j, le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (hw i))) ?_⟩
  rw [← Finset.sum_mul, hs, one_mul]

/-- Restore the physical prices after averaging. A single assignment attains
at least the average of the class rewards. The score gain is in ordinary nats,
while the class error multiplies the doubled score. -/
theorem score_le_of_classes (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (κ K : ℝ)
    {n : ℕ} {C : Type} [Fintype C] (w : C → ℝ) (Q : C → Measure (V × Bool → Space n))
    [∀ j, IsProbabilityMeasure (Q j)] (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hp : ∀ j i, Integrable (fun z => ‖z i‖ ^ 2) (Q j))
    (hclass : ∀ j, ClassPricedComparison E l p x κ K (Q j))
    (havg : (draftChannel (incoming E) l p).average (LupinMixture.mix w Q) (fun _ => id))
    (scoreGain classCost : ℝ)
    (hscore : (∑ i, (draftChannel (incoming E) l p).score (LupinMixture.mix w Q) i) ≤
      (∑ j, w j * ∑ i, (draftChannel (incoming E) l p).score (Q j) i) + scoreGain)
    (hcost : (∑ j, w j * (K * (ScalarIC.totalCorrelation (Q j)).toReal)) ≤ classCost) :
    ∃ P : V → Assignment (Fin n),
      (∑ i, (draftChannel (incoming E) l p).score (LupinMixture.mix w Q) i) ≤
        (n : ℝ) * (reward E l p x κ P / 2) + scoreGain + classCost / 2 := by
  classical
  let H := draftChannel (incoming E) l p
  let e := fun (j : C) (i : V × Bool) => ∫ z, ‖z i‖ ^ 2 ∂Q j
  change (∑ i, H.score (LupinMixture.mix w Q) i) ≤
    (∑ j, w j * ∑ i, H.score (Q j) i) + scoreGain at hscore
  change ∃ P : V → Assignment (Fin n), (∑ i, H.score (LupinMixture.mix w Q) i) ≤
    (n : ℝ) * (reward E l p x κ P / 2) + scoreGain + classCost / 2
  choose P hP using hclass
  have hP' (j : C) : 2 * (∑ i, H.score (Q j) i) -
      (∑ i, normalizedPrice l p x i * e j i) ≤
      (n : ℝ) * contactReward E l p x κ (P j) + K * (ScalarIC.totalCorrelation (Q j)).toReal := by
    simpa only [ClassPricedComparison, draftPhysicalScore_eq (incoming E) l p (Q j) (hp j),
      H, draft_energy, normalizedPrice, e, mul_assoc] using hP j
  have he (i : V × Bool) : (∑ j, w j * e j i) ≤ n := by
    change (∑ j, w j * ∫ z, ‖z i‖ ^ 2 ∂Q j) ≤ n
    rw [← LupinMixture.integral_mix w Q hw (fun j => hp j i)]
    simpa [draftChannel, ScalarIC.unit] using (havg i).2
  have hprice : (∑ j, w j * ∑ i, normalizedPrice l p x i * e j i) ≤
      (n : ℝ) * ∑ i, normalizedPrice l p x i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = normalizedPrice l p x i * ∑ j, w j * e j i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ normalizedPrice l p x i * n :=
        mul_le_mul_of_nonneg_left (he i) (normalizedPrice_nonneg l p x hx hx' i)
      _ = _ := mul_comm _ _
  let r := fun j => contactReward E l p x κ (P j)
  have havP := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hP' j) (hw j))
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at havP
  have hdouble : (∑ j, w j * (2 * ∑ i, H.score (Q j) i)) =
      2 * ∑ j, w j * ∑ i, H.score (Q j) i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcontact : (∑ j, w j * ((n : ℝ) * r j)) = (n : ℝ) * ∑ j, w j * r j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j, w j * (2 * ∑ i, H.score (Q j) i)) -
    (∑ j, w j * ∑ i, normalizedPrice l p x i * e j i) ≤
    (∑ j, w j * ((n : ℝ) * r j)) + ∑ j, w j * (K * (ScalarIC.totalCorrelation (Q j)).toReal)
    at havP
  rw [hdouble, hcontact] at havP
  obtain ⟨j, hj⟩ := weighted_best w r hw hs
  have hbest := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine ⟨P j, ?_⟩
  rw [reward_eq_contact_add_prices]
  change _ ≤ (n : ℝ) * ((r j + ∑ i, normalizedPrice l p x i) / 2) + scoreGain + classCost / 2
  linarith only [hscore, hcost, hprice, havP, hbest]

end Networks.Heat
