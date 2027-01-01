import Networks.HeatAverageSupport
import Networks.LupinDiscrete

/-! Entropy cost of mixing posterior laws, charged at each receiver to its neighborhood. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Letters Letters.Channel Letters.Smoothed MeasureTheory

private theorem smoothed_entropy_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n : ℕ} (Q : Measure Ω) {g : Ω → α} {f : α → Space n}
    (hg : Measurable g) (hf : Measurable f) :
    entropy (Q.map g) f = entropy Q (f ∘ g) := by
  unfold entropy
  rw [← GaussianChannel.density_map (Q.map g) hf, Measure.map_map hf hg,
    GaussianChannel.density_map Q (hf.comp hg)]

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem score_le_local (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    {K : Type} [Fintype K] (w : K → ℝ) (Q : K → Measure (V × Bool → Space n))
    [∀ k, IsProbabilityMeasure (Q k)] (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hp : ∀ k i, Integrable (fun x => ‖x i‖ ^ 2) (Q k)) (i : V × Bool) :
    let H := draftChannel (incoming E) l p
    H.score (LupinMixture.mix w Q) i ≤ (∑ k, w k * H.score (Q k) i) +
      LupinMixture.information w (fun k => (Q k).map
        (fun x : V × Bool → Space n => fun j : senders E i.1 => x j)) := by
  let H := draftChannel (incoming E) l p
  let g : (V × Bool → Space n) → (senders E i.1 → Space n) := fun x j => x j
  let j : senders E i.1 := ⟨i, mem_senders.mpr (Or.inl rfl)⟩
  let S := restrictedSignal (n := n) E l p i
  let N := fun z => S z - (H.gain i i : ℝ) • z j
  let R := fun k => (Q k).map g
  have hg : Measurable g := Measurable.of_eval (fun j => measurable_pi_apply j.val)
  have hS : Measurable S := measurable_restrictedSignal E l p i
  have hN : Measurable N := hS.sub ((measurable_pi_apply j).const_smul (H.gain i i : ℝ))
  let (k : K) : IsProbabilityMeasure (R k) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hR (k : K) (j' : senders E i.1) : Integrable (fun z => ‖z j'‖ ^ 2) (R k) :=
    (integrable_map_measure ((measurable_pi_apply j').norm.pow_const 2).aestronglyMeasurable
      hg.aemeasurable).mpr (hp k j'.val)
  have hSqS (k : K) : Integrable (fun z => ‖S z‖ ^ 2) (R k) :=
    integrable_sq_restrictedSignal E l p i (R k) (hR k)
  have hSqN (k : K) : Integrable (fun z => ‖N z‖ ^ 2) (R k) := by
    have hS2 := (memLp_two_iff_integrable_sq_norm hS.aestronglyMeasurable).mpr (hSqS k)
    have hj2 := (memLp_two_iff_integrable_sq_norm (measurable_pi_apply j).aestronglyMeasurable).mpr
      (hR k j)
    exact (memLp_two_iff_integrable_sq_norm hN.aestronglyMeasurable).mp
      (hS2.sub (hj2.const_smul (H.gain i i : ℝ)))
  have hsig : (fun x : V × Bool → Space n => H.signal x i) = S ∘ g :=
    funext (signal_eq_restrict E l p i)
  have hint : (fun x : V × Bool → Space n => H.interference x i) = N ∘ g := by
    funext x
    rw [ScalarIC.interference, signal_eq_restrict E l p i x]
    rfl
  have hM : (LupinMixture.mix w Q).map g = LupinMixture.mix w R :=
    LupinDiscrete.map_mix w Q hg
  have hSavg := (LupinMixture.entropy_sub_average_bounds w R hw hs hS hSqS).2
  have hNavg := (LupinMixture.entropy_sub_average_bounds w R hw hs hN hSqN).1
  have hscomp (P : Measure (V × Bool → Space n)) :
      H.score P i = entropy (P.map g) S - entropy (P.map g) N := by
    rw [ScalarIC.score, hsig, hint, smoothed_entropy_map P hg hS, smoothed_entropy_map P hg hN]
  change H.score (LupinMixture.mix w Q) i ≤ (∑ k, w k * H.score (Q k) i) +
    LupinMixture.information w R
  simp_rw [hscomp, hM, mul_sub, Finset.sum_sub_distrib]
  linarith only [hSavg, hNavg]

/-- The rise in the sum of scores is at most two copies of the class information
at each vertex, since both positive entropy terms use only its neighborhood. -/
theorem sum_score_le_local (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    {K : Type} [Fintype K] (w : K → ℝ) (Q : K → Measure (V × Bool → Space n))
    [∀ k, IsProbabilityMeasure (Q k)] (hw : ∀ k, 0 < w k) (hs : ∑ k, w k = 1)
    (hp : ∀ k i, Integrable (fun x => ‖x i‖ ^ 2) (Q k)) :
    (∑ i, (draftChannel (incoming E) l p).score (LupinMixture.mix w Q) i) ≤
      (∑ k, w k * ∑ i, (draftChannel (incoming E) l p).score (Q k) i) +
        2 * ∑ v, LupinMixture.information w (fun k => (Q k).map
          (fun x : V × Bool → Space n => fun j : senders E v => x j)) := by
  let H := draftChannel (incoming E) l p
  let inf := fun v => LupinMixture.information w (fun k => (Q k).map
    (fun x : V × Bool → Space n => fun j : senders E v => x j))
  calc
    _ ≤ ∑ i, ((∑ k, w k * H.score (Q k) i) + inf i.1) :=
      Finset.sum_le_sum (fun i _ => score_le_local E l p w Q hw hs hp i)
    _ = _ := by
      change _ = (∑ k, w k * ∑ i, H.score (Q k) i) + 2 * ∑ v, inf v
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      simp [two_mul]

end Networks.Heat
