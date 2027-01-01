import Networks.PriceGapData
import Networks.PriceBase

/-! Identify the common-contact channel used for the projection gap with
the physical channel in the heat estimate, including the edge reserve. -/

noncomputable section

namespace Networks.PriceGap

open GapCore Lupin Expansion.Projection

def links (l : CoreScore.Links) (p : DraftPower) : Links :=
  ⟨l.noise, l.weak, l.edge, p.first, p.second⟩

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]

theorem channel_eq (E : EdgeSet J S) (l : CoreScore.Links) (p : DraftPower) :
    draftChannel (Heat.incoming E) l (fun _ => p) = channel E (links l p) := by
  unfold draftChannel channel
  apply congrArg ScalarIC.unit
  funext i j
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩ <;>
    simp [gain, draftGain, links]

omit [Fintype J] [DecidableEq J] [DecidableEq S] in
theorem pairedTarget_eq (l : CoreScore.Links) (p : DraftPower) (b : Bool) :
    pairedTarget (T := S) (links l p) b =
      Price.rate l p (slotRank S false) b := by
  cases b
  · rfl
  · simp [pairedTarget, directGain, slotRank, CoreScore.isolatedRate, Price.rate,
      links, draftSecondSNR, draftPowerB, physicalR, mul_pow]

omit [DecidableEq J] [DecidableEq S] in
theorem coreTarget_eq (l : CoreScore.Links) (p : DraftPower) :
    2 * coreTarget (J := J) (T := S) (links l p) =
      ∑ _v : Vertex J S, draftRankRate l p (slotRank S false) := by
  unfold coreTarget Users
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change 2 * (∑ b : Bool, pairedTarget (T := S) (links l p) b) = _
  rw [Fintype.sum_bool, pairedTarget_eq, pairedTarget_eq, Price.rate, Price.rate, draftRankRate]
  ring

omit [DecidableEq J] [DecidableEq S] in
theorem rank_total (hS : 1 < Fintype.card S) :
    (∑ _v : Vertex J S, slotRank S false) = (Fintype.card J : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast (show 0 < Fintype.card S by omega)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, slotRank,
    Fintype.card_prod, Nat.cast_mul]
  field_simp

omit [DecidableEq J] [DecidableEq S] in
theorem reward_eq (hS : 1 < Fintype.card S) (E : EdgeSet J S)
    (l : CoreScore.Links) (p : DraftPower) (κ : ℝ) {n : ℕ}
    (P : Vertex J S → Assignment (Fin n)) :
    Heat.reward E l (fun _ => p) (fun _ => slotRank S false) κ P =
      reward E (coreTarget (J := J) (T := S) (links l p))
        (Price.slope l p (slotRank S false)) κ P := by
  obtain ⟨hx,hx'⟩ := rank_open hS false
  unfold Heat.reward reward rankDeviation Price.slope
  simp_rw [draft_pair_eq l p hx hx']
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    rank_total (J := J) hS, coreTarget_eq]

/-- The factor 2 belongs to the entire restored reward, including the
penalty for edge overlaps. -/
theorem finiteComparison_of_window (hS : 1 < Fintype.card S)
    {D : ℕ} (E : EdgeSet J S) (hE : Heat.Bounded D E)
    {l : CoreScore.Links} {T κ K : ℝ} (hw : Heat.Window D l T κ K)
    {p : DraftPower} (hp : DraftPriceWindow l p (slotRank S false) T) :
    FiniteComparison (channel E (links l p)) E
      (coreTarget (J := J) (T := S) (links l p))
      (Price.slope l p (slotRank S false)) κ K := by
  obtain ⟨hx,hx'⟩ := rank_open hS false
  have h : Heat.FiniteComparison E l (fun _ => p) (fun _ => slotRank S false) κ K :=
    hw E hE (fun _ => p) (fun _ => slotRank S false)
    (fun _ => hx) (fun _ => hx') (fun _ => hp)
  unfold Heat.FiniteComparison at h
  rw [channel_eq] at h
  intro n hn ν _ hs hpow htc
  obtain ⟨P,hP⟩ := h hn ν hs hpow htc
  rw [reward_eq hS] at hP
  exact ⟨P,hP⟩

end Networks.PriceGap
