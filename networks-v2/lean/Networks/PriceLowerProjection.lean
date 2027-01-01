import Networks.PriceLowerAggregate
import Networks.PriceLowerDirections
import Networks.PriceLowerTrim
import Networks.PriceLower

/-!
Select a common inner length and an interference tolerance before choosing
the finite-dimensional witness. For each desired probability of error this
gives a joint code of at least the requested length. Neither the witness
dimension nor the rate of convergence of its overlaps has to be known.
-/

noncomputable section

namespace Networks.Price

open Expansion.Projection Filter Lupin
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- Simultaneous operational rates for a unit-power channel with
asymptotically orthogonal signal spaces. -/
theorem projected_region_approx (hc : RobustCoding) (H : ScalarIC ι)
    (hunit : ∀ i, H.power i = 1) (hg : ∀ i, 0 < (H.gain i i : ℝ))
    (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∃ P : ι → Assignment (Fin d),
      (∀ i, |rank (P i) - x i| < ε) ∧
      (∀ i j, i ≠ j → H.gain i j ≠ 0 → overlap (P i) (P j) < ε)) :
    (fun i => CoreScore.isolatedRate (H.gain i i) (x i)) ∈ H.region := by
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (hx i).le (Real.log_nonneg
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hx i).le)))) (by norm_num)
  intro ε hε N
  let α := ε / (Fintype.card ι + 1 : ℝ)
  have hα : 0 < α := by unfold α; positivity
  have heq : Fintype.card ι * α + α = ε := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have hsum : Fintype.card ι * α ≤ ε := (le_add_of_nonneg_right hα.le).trans_eq heq
  have hle : α ≤ ε :=
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hα.le)).trans_eq heq
  have hcodes := eventually_all.mpr fun i => hc _ _ _ (hg i) (hx i) hα
  obtain ⟨B,hBN,hh⟩ := ((eventually_ge_atTop (N+1)).and hcodes).exists
  have hB : 0 < B := by omega
  choose δ hδ hu using hh
  have htol : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t < δ i ∧ ∀ j,
      t < Real.sqrt (δ i) / ((Fintype.card ι : ℝ) + 1) / (|(H.gain i j : ℝ)| + 1) := by
    refine eventually_all.mpr fun i => (gt_mem_nhds (hδ i)).and (eventually_all.mpr fun j => ?_)
    have := hδ i
    exact gt_mem_nhds (by positivity)
  obtain ⟨t, ht, htol'⟩ := (eventually_mem_nhdsWithin.and
    (htol.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  have hp := smallDirections_of_trim trim (fun i j => i ≠ j ∧ H.gain i j ≠ 0) x
  obtain ⟨d,hd,r,C,hr,hcross⟩ := hp (by
    intro η hη
    obtain ⟨d,hd,P,hr,ho⟩ := ha η hη
    exact ⟨d,hd,P,hr,fun i j h => ho i j h.1 h.2⟩) B hB t ht
  let U := fun i => Classical.choice (hu i d (r i) hd ((hr i).trans (htol' i).1))
  obtain ⟨v,hv,hrate,herr⟩ := aggregate H hunit x hα hsum r C δ U
    (fun i j hne hgain u => (hcross i j ⟨hne,hgain⟩ u).trans
      (mul_le_mul_of_nonneg_right ((htol' i).2 j).le (norm_nonneg _))) hδ
  refine ⟨d*B, Nat.mul_pos hd hB, le_trans (show N ≤ B by omega)
    (Nat.le_mul_of_pos_left B hd), v, hv, ?_, herr⟩
  exact fun i => (sub_le_sub_left hle _).trans (hrate i)

variable {V κ : Type}

private def pairDirection {d : ℕ} (P : V → Assignment (Fin d)) (i : V × Bool) :=
  if i.2 then Graph.complement (P i.1) else P i.1

private def fraction (x : V → ℝ) (i : V × Bool) :=
  if i.2 then 1 - x i.1 else x i.1

private theorem close_rank {d : ℕ} [Nonempty (Fin d)] (P : V → Assignment (Fin d))
    {x : V → ℝ} {ε : ℝ} (hr : ∀ v, |rank (P v) - x v| < ε)
    (i : V × Bool) : |rank (pairDirection P i) - fraction x i| < ε := by
  rcases i with ⟨i, _ | _⟩
  · exact hr i
  · simp only [pairDirection, fraction, ↓reduceIte, Graph.rank_complement]
    rw [show 1 - rank (P i) - (1 - x i) = -(rank (P i) - x i) by ring, abs_neg]
    exact hr i

private theorem cross_overlap {d : ℕ} [Fintype V] [DecidableEq V]
    {E : Finset (V × V)} {P : V → Assignment (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ e ∈ E, overlap (P e.1) (P e.2) < ε)
    (l : CoreScore.Links) (p : V → DraftPower) (i j : V × Bool) (hne : i ≠ j)
    (hg : draftGain (Heat.incoming E) l p i j ≠ 0) :
    overlap (pairDirection P i) (pairDirection P j) < ε := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    have hij : (j,i) ∈ E := by
      by_contra ht
      exact hg (by simp [draftGain, h, ht])
    rw [GraphFillers.overlap_symm]
    exact hz (j,i) hij
  · by_cases h : i = j
    · subst j
      simpa [pairDirection, overlap, Graph.complement, mul_sub, (P i).property.2,
        Capacity.Edge.tau] using hε
    · exact (hg (by simp [draftGain, h])).elim
  · by_cases h : i = j
    · subst j
      simpa [pairDirection, overlap, Graph.complement, sub_mul, (P i).property.2,
        Capacity.Edge.tau] using hε
    · exact (hg (by simp [draftGain, h])).elim
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact (hg (by simp [draftGain, h])).elim

/-- Apply the generic projection bound to the two complementary senders
at each vertex. The incoming edge uses the first sender's power root. -/
theorem achievable_of_robust [Fintype V] [DecidableEq V] [Fintype κ]
    (hc : RobustCoding) {E : Finset (V × V)} {x : V → ℝ}
    (e : (V × Bool) ≃ κ) (l : CoreScore.Links) (p : V → DraftPower)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (ha : ApproxApproaches E x) :
    (target l p x ∘ e.symm) ∈ (reindex e (draftChannel (Heat.incoming E) l p)).region := by
  let H := reindex e (draftChannel (Heat.incoming E) l p)
  have hrate (i : V × Bool) : target l p x i =
      CoreScore.isolatedRate (draftGain (Heat.incoming E) l p i i) (fraction x i) := by
    rcases i with ⟨v, _ | _⟩ <;>
      simp [target, rate, CoreScore.isolatedRate, draftGain, fraction, draftFirstSNR,
        draftSecondSNR, draftPowerB, physicalR, mul_pow]
  have hg (i : V × Bool) : 0 < (draftGain (Heat.incoming E) l p i i : ℝ) := by
    rcases i with ⟨v, _ | _⟩ <;> simp only [draftGain, ↓reduceIte]
    · exact_mod_cast (p v).first_pos
    · exact_mod_cast mul_pos l.noise_pos (p v).second_pos
  have hf (i : V × Bool) : 0 < fraction x i := by
    rcases i with ⟨v, _ | _⟩
    · exact hx v
    · exact sub_pos.mpr (hx1 v)
  have hfun : target l p x ∘ e.symm =
      fun i => CoreScore.isolatedRate (H.gain i i) ((fraction x ∘ e.symm) i) :=
    funext fun i => hrate (e.symm i)
  rw [hfun]
  refine projected_region_approx hc H (fun _ => rfl) (fun i => hg (e.symm i)) _
    (fun i => hf (e.symm i)) ?_
  intro ε hε
  obtain ⟨d,hd,P,hr,ho⟩ := ha ε hε
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨d,hd,pairDirection P ∘ e.symm,fun i => close_rank P hr (e.symm i),?_⟩
  intro i j hne hgain
  exact cross_overlap hε ho l p _ _ (e.symm.injective.ne hne) hgain

end Networks.Price
