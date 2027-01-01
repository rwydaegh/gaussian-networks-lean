import Networks.ExactThirdGate
import Networks.ExactThirdInfo

/-! Information across the destination after the A and B observations are revealed. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory RelayChannel Letters.Channel Letters.ScoreTest Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "Q" => project H G g c gatesAB
local notation "U₀" => upstream c destUpstream
local notation "Y" => fun w v => RelayChannel.observed (channel H G g) c v w

private theorem dest_side_fresh (S : Set (Node k (Fin k))) (hs : S ⊆ destBoundary)
    (v : Node k (Fin k)) (hv : v ∈ destBoundary) (hvS : v ∉ S) :
    info c.baseLaw (fun w => ((Q w, KL.pick S (Y w)), w.1)) ((N).observed c v) ≤
      info c.baseLaw U₀ ((N).observed c v) := by
  have hY : Measurable Y := Measurable.of_eval ((N).measurable_observed c)
  have he := fresh_family c (U := destUpstream) hY
    (fun j => {j}) (fun j hj => by
      refine Set.disjoint_left.mpr fun x hx hxj => ?_
      have h : x = j := Set.mem_singleton_iff.mp hxj
      subst x
      exact Set.disjoint_left.mp (destCut H G g).disjoint hx hj)
    (fun i j hij => Set.disjoint_singleton.mpr hij)
    (fun i hi T hu ht w =>
      (N).observed_on_upstream c (destCut H G g) i hi hu (ht (by simp)) w)
    S hs v hv hvS
  let f : ((S → Space n) × c.Base) → ((↥(gatesAB : Set (Obs k k)) → Label n) ×
      (S → Space n)) × c.M := fun p => ((Q p.2, p.1), p.2.1)
  have hf : Measurable f := (((measurable_project H G g c gatesAB).comp measurable_snd).prodMk
    measurable_fst).prodMk measurable_snd.fst
  have hP : Measurable (fun w => KL.pick S (Y w)) := (KL.measurable_pick S).comp hY
  have hU : Measurable U₀ := measurable_upstream c destUpstream
  have hV := (N).measurable_observed c v
  have h := KL.info_map_le c.baseLaw hV (hP.prodMk hU) hf
  have hcomp : f ∘ (fun w => (KL.pick S (Y w), U₀ w)) =
      fun w => ((Q w, KL.pick S (Y w)), w.1) := by
    funext w
    simp only [Function.comp_apply, f, gateAB_on_dest]
    rfl
  rw [hcomp] at h
  have hm := (((measurable_project H G g c gatesAB).prodMk hP).prodMk measurable_fst)
  rw [info_comm hm hV]
  rw [info_comm (hP.prodMk hU) hV] at he
  exact h.trans (le_of_eq he)

set_option maxHeartbeats 1500000 in
/-- The gate information and the sum of residual destination informations
bound the physical message information. -/
theorem third_with_coordinates
    (hn : 0 < (n : ℝ)) (b : Node k (Fin k) → ℝ)
    (hAB : info c.baseLaw (upstream c gateUpstream) Q ≠ ∞)
    (hcoord : ∀ v ∈ destBoundary,
      let I := info c.baseLaw U₀ ((N).observed c v)
      I ≠ ∞ ∧ (I.toReal - (info c.baseLaw Q ((N).observed c v)).toReal) / n ≤ b v) :
    (N).messageInfo c / (n : ℝ) ≤
      (info c.baseLaw (upstream c gateUpstream) Q).toReal / n +
        ∑ v, if v ∈ destBoundary then b v else 0 := by
  have hM : Measurable (Prod.fst : c.Base → c.M) := measurable_fst
  have hQ : Measurable Q := measurable_project H G g c gatesAB
  have hY : Measurable Y := Measurable.of_eval ((N).measurable_observed c)
  have hA := measurable_upstream c (gateUpstream : Set (Node k (Fin k)))
  have hbase := KL.info_map_le c.baseLaw hQ hA (measurable_fst : Measurable (Prod.fst : c.Base → c.M))
  change info c.baseLaw Q Prod.fst ≤ _ at hbase
  rw [info_comm hQ hM, info_comm hQ hA] at hbase
  have hcap (v : Node k (Fin k)) (hv : v ∈ destBoundary) :
      (info c.baseLaw U₀ ((N).observed c v)).toReal -
        (info c.baseLaw Q ((N).observed c v)).toReal ≤ b v * n :=
    (div_le_iff₀ hn).mp (hcoord v hv).2
  have h := KL.side_cut_bound (μ := c.baseLaw) (U := U₀) hM hQ hY destBoundary
    (fun v => b v * n) (ne_top_of_le_ne_top hAB hbase) (dest_side_fresh H G g c)
    (fun v hv => (hcoord v hv).1) hcap
  let decode : ((↥(gatesAB : Set (Obs k k)) → Label n) × (destBoundary → Space n)) →
      (Node k (Fin k) → Space n) := fun p v => if hv : v ∈ destBoundary then p.2 ⟨v, hv⟩ else 0
  have hd : Measurable decode := by
    apply Measurable.of_eval
    intro v
    by_cases hv : v ∈ destBoundary
    · simpa only [decode, dite_eq_left hv, Function.comp_def] using
        (measurable_pi_apply (⟨v, hv⟩ : destBoundary)).comp measurable_snd
    · simp [decode, hv]
  have hdec : decode ∘ (fun w => (Q w, KL.pick destBoundary (Y w))) =
      (N).boundary c destBoundary := by
    funext w v
    by_cases hv : v ∈ destBoundary <;> simp [hv, decode, boundary, mask, KL.pick]
  have hle := KL.info_map_le c.baseLaw hM (hQ.prodMk ((KL.measurable_pick destBoundary).comp hY)) hd
  change info c.baseLaw Prod.fst (decode ∘ (fun w => (Q w, KL.pick destBoundary (Y w)))) ≤
    info c.baseLaw Prod.fst (fun w => (Q w, KL.pick destBoundary (Y w))) at hle
  rw [hdec] at hle
  have hI := ENNReal.toReal_mono h.1 ((info_le_dest_boundary H G g c).trans hle)
  have h0 := ENNReal.toReal_mono hAB hbase
  have hbound := hI.trans (h.2.trans (add_le_add h0 le_rfl))
  rw [(N).messageInfo_eq]
  refine (div_le_div_of_nonneg_right hbound hn.le).trans_eq ?_
  rw [add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ destBoundary <;> simp [hv, hn.ne']

end Networks.Exact.Phys
