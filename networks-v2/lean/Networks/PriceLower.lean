import Networks.GraphLower
import Networks.PriceBase
import Networks.PriceReindex
import Networks.ProjectedAWGN
import Networks.HeatInterface

/-!
Projected coding for a different pair of gain roots at every vertex.
The finite witnesses may change dimension and ranks. Orthogonality on
the edges is required at each witness, before taking the limit.
-/

noncomputable section

namespace Networks.Price

open Expansion.Projection Filter Lupin
open scoped Topology

variable {V κ : Type} {d : ℕ}

private def direction (P : V → Assignment (Fin d)) (i : V × Bool) : Assignment (Fin d) :=
  if i.2 then Graph.complement (P i.1) else P i.1

private theorem aligned [DecidableEq V] [Nonempty (Fin d)]
    {P : V → Assignment (Fin d)} {incoming : V → Finset V}
    (hz : ∀ v, ∀ w ∈ incoming v, overlap (P w) (P v) = 0)
    (l : CoreScore.Links) (p : V → DraftPower) (i j : V × Bool) (hne : i ≠ j)
    (hg : draftGain incoming l p i j ≠ 0) :
    (direction P i).val * (direction P j).val = 0 := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    have hij : j ∈ incoming i := by
      by_contra ht
      exact hg (by simp [draftGain, h, ht])
    apply GraphFillers.product_zero_of_overlap (P i) (P j)
    rw [GraphFillers.overlap_symm]
    exact hz i j hij
  · by_cases h : i = j
    · subst j
      simp [direction, Graph.complement, mul_sub, (P i).property.2]
    · exact (hg (by simp [draftGain, h])).elim
  · by_cases h : i = j
    · subst j
      simp [direction, Graph.complement, sub_mul, (P i).property.2]
    · exact (hg (by simp [draftGain, h])).elim
  · have h : i ≠ j := by rintro rfl; exact hne rfl
    exact (hg (by simp [draftGain, h])).elim

private theorem direct_rates [DecidableEq V] [Nonempty (Fin d)]
    (P : V → Assignment (Fin d)) (incoming : V → Finset V)
    (l : CoreScore.Links) (p : V → DraftPower) (i : V × Bool) :
    target l p (fun v => rank (P v)) i =
      CoreScore.isolatedRate (draftGain incoming l p i i) (rank (direction P i)) := by
  rcases i with ⟨v, _ | _⟩ <;>
    simp [target, rate, CoreScore.isolatedRate, draftGain, direction, draftFirstSNR,
      draftSecondSNR, draftPowerB, physicalR, mul_pow]

private theorem isolated_nonneg (g : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ CoreScore.isolatedRate g x := by
  have hs := div_nonneg (sq_nonneg g) hx
  exact div_nonneg (mul_nonneg hx (Real.log_nonneg (le_add_of_nonneg_right hs))) (by norm_num)

/-- A finite family of orthogonal projections gives simultaneous rates
at the actual ranks, including zero and full ranks. -/
theorem achievable_exact [DecidableEq V] [Fintype κ] (e : (V × Bool) ≃ κ)
    (l : CoreScore.Links) (p : V → DraftPower) (incoming : V → Finset V)
    (hd : 0 < d) (P : V → Assignment (Fin d))
    (hz : ∀ v, ∀ w ∈ incoming v, overlap (P w) (P v) = 0) :
    (target l p (fun v => rank (P v)) ∘ e.symm) ∈
      (reindex e (draftChannel incoming l p)).region := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine CoreScore.projected_region _ (direction P ∘ e.symm) CoreScore.singleProjectionCoding
    hd (fun _ => rfl) ?_ _ ?_ (fun i => direct_rates P incoming l p (e.symm i))
  · intro i j hne hg
    exact aligned hz l p _ _ (e.symm.injective.ne hne) hg
  · intro i
    rw [Function.comp_apply, direct_rates P incoming]
    apply isolated_nonneg
    let Q := direction P (e.symm i)
    have h := overlap_nonneg Q Q
    rw [overlap, Q.property.2] at h
    exact h

private theorem target_nonneg (l : CoreScore.Links) (p : V → DraftPower) (x : V → ℝ)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (i : V × Bool) :
    0 ≤ target l p x i := by
  rcases i with ⟨v, _ | _⟩
  · exact isolated_nonneg (p v).first (hx v).le
  · simpa [CoreScore.isolatedRate, target, rate, draftSecondSNR, draftPowerB, physicalR,
      mul_pow] using isolated_nonneg ((l.noise : ℝ) * (p v).second) (sub_pos.mpr (hx1 v)).le

private theorem rate_continuous (l : CoreScore.Links) (p : DraftPower) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (b : Bool) :
    ContinuousAt (fun y => rate l p y b) x := by
  have hy := sub_pos.mpr hx1
  cases b <;> simp only [rate, draftFirstSNR, draftSecondSNR, draftPowerB, physicalR] <;>
    fun_prop (disch := positivity)

variable [Fintype V] [DecidableEq V] [Fintype κ]

/-- At every limit point of exact orthogonal assignments, the whole
vector is jointly achievable for the same channel and the same user order. -/
theorem achievable {E : Finset (V × V)} {x : V → ℝ}
    (e : (V × Bool) ≃ κ) (l : CoreScore.Links) (p : V → DraftPower)
    (hx : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (ha : Approaches E x) :
    (target l p x ∘ e.symm) ∈ (reindex e (draftChannel (Heat.incoming E) l p)).region := by
  refine ⟨fun i => target_nonneg l p x hx hx1 (e.symm i), ?_⟩
  intro ε hε N
  have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ i : V × Bool,
      target l p x i - ε/2 < rate l (p i.1) (x i.1 + u) i.2 := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun u : ℝ => x i.1 + u) (𝓝 0) (𝓝 (x i.1)) := by
      simpa using (tendsto_const_nhds (x := x i.1)).add (tendsto_id (x := (𝓝 (0 : ℝ))))
    exact ht.eventually ((rate_continuous l (p i.1) (hx i.1) (hx1 i.1) i.2).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hε))))
  obtain ⟨δ, hδ, hdist⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨d, hd, P, hr, hz⟩ := ha δ hδ
  have hz' : ∀ v, ∀ w ∈ Heat.incoming E v, overlap (P w) (P v) = 0 := by
    intro v w hw
    exact hz (w, v) (by simpa [Heat.incoming] using hw)
  obtain ⟨n, hn, hle, u, hpow, hR, herr⟩ :=
    (achievable_exact e l p _ hd P hz').2 (ε/2) (half_pos hε) N
  refine ⟨n, hn, hle, u, hpow, ?_, herr.trans (half_le_self hε.le)⟩
  intro i
  have hi := hdist (show dist (rank (P (e.symm i).1) - x (e.symm i).1) 0 < δ by
    rw [Real.dist_eq, sub_zero]; exact hr _) (e.symm i)
  rw [add_sub_cancel] at hi
  refine le_trans ?_ (hR i)
  simp only [Function.comp_apply, target] at hi ⊢
  linarith only [hi]

end Networks.Price
