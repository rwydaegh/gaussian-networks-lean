import Networks.ICSumEffectiveSuccess
import Networks.ICSumTableLawEncode

/-!
For any fixed finite scalar interference channel with rational gains, the
strict expected energy tests and a certified upper bound for the joint
error are computable from finite descriptions. Joint error is bounded by
the sum of the marginal error probabilities. Each marginal success
probability is approached from below by summing Gaussian cell masses.
-/

noncomputable section
namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational MeasureTheory Capacity Filter
open scoped Topology

variable {ι : Type} [Fintype ι] (H : ScalarIC ι)

namespace Catalogue

def good (c : Catalogue ι) (i : ι) (t k : ℕ) : QCode :=
  QCode.div
    (qSumPi (fun j => (row c j).1 + 1) fun m =>
      (row c i).successLower c.1 (m (Fintype.equivFin ι i)) (shift H c m i) t k)
    (∏ j, Fintype.card (users c j).M, 0, 0)

def bound (c : Catalogue ι) (t k : ℕ) : QCode :=
  qSumF fun i => QCode.add (1,0,0) (QCode.neg (good H c i t k))

theorem good_comp (i : ι) :
    Computable (fun p : Catalogue ι × ℕ × ℕ => good H p.1 i p.2.1 p.2.2) := by
  refine QCode.div_comp.comp
    (qSumPi_comp (M := fun p : Catalogue ι × ℕ × ℕ => fun j => (row p.1 j).1 + 1)
      (fun j => (sizes_comp j).comp Computable.fst) ?_)
    ((card_comp.comp Computable.fst).pair (Computable.const _))
  apply Computable₂.mk
  have hc : Computable (fun p : (Catalogue ι × ℕ × ℕ) × Labels ι => p.1.1) :=
    Computable.fst.comp Computable.fst
  exact Raw.successLower_comp ((row_comp i).comp hc) (Computable.fst.comp hc)
    ((qRead_comp _).comp Computable.snd)
    (shift_comp H i (hc.comp Computable.fst) (Computable.snd.comp Computable.fst)
      Computable.snd).to₂
    (Computable.fst.comp (Computable.snd.comp Computable.fst))
    (Computable.snd.comp (Computable.snd.comp Computable.fst))

theorem bound_comp :
    Computable (fun p : Catalogue ι × ℕ × ℕ => bound H p.1 p.2.1 p.2.2) :=
  qSumF_comp fun i => QCode.add_comp.comp (Computable.const _)
    (QCode.neg_comp.comp (good_comp H i))

theorem good_spec (c : Catalogue ι) (i : ι) :
    Below (fun t k => ((good H c i t k).val : ℝ)) (success H (users c) i) := by
  classical
  have hv (r : ℕ) : QCode.val (r,0,0) = r := by simp [QCode.val]
  rw [success_eq]
  simp only [good, QCode.val_div, qSumPi_val, hv, Rat.cast_div, Rat.cast_sum,
    Rat.cast_natCast, Nat.cast_prod, Rat.cast_prod]
  refine Below.div ?_ (by positivity)
  apply Below.sum
  intro m
  change ScalarIC.Messages (users c) at m
  change Below (fun t k => (((row c i).successLower c.1
    (packed c m (Fintype.equivFin ι i)) (shift H c (packed c m) i) t k).val : ℝ)) _
  simp only [packed_apply]
  exact Raw.successLower_spec _ _ _ _ _ (shift_eq H c m i)

theorem bound_spec (c : Catalogue ι) :
    (∀ t k, H.jointError (users c) ≤ ((bound H c t k).val : ℝ)) ∧
      ∃ g : ℕ → ℝ, (∀ t, Tendsto (fun k => ((bound H c t k).val : ℝ)) atTop (𝓝 (g t))) ∧
        Tendsto g atTop (𝓝 (∑ i, (1 - success H (users c) i))) := by
  have ho : QCode.val (1,0,0) = 1 := by norm_num [QCode.val]
  simp only [bound, qSumF_val, QCode.val_add, ho, QCode.val_neg, Rat.cast_sum,
    Rat.cast_sub, Rat.cast_one, ← sub_eq_add_neg]
  obtain ⟨hl,ht⟩ := Below.failure (good_spec H c)
  exact ⟨fun t k => (failure_bounds H _).1.trans (hl t k), ht⟩

end Catalogue

open Catalogue in
/-- A computable test family that is sound for actual codes and complete
for finite rational tables with a strict expected-power margin. -/
theorem effective : Effective H := by
  refine effective_of_tables H (α := Catalogue ι) Prod.fst users (bound H) energy
    Computable.fst card_comp (bound_comp H) energy_comp energy_iff
    (fun c => (bound_spec H c).1) (fun c => (bound_spec H c).2) ?_
  intro d v hv
  obtain ⟨b,hm,he,hp⟩ := encode_users H v hv
  let c : Catalogue ι := (d, fun i => b ((Fintype.equivFin ι).symm i))
  have hc : users c = fun i => (b i).user d := by
    funext i
    unfold users Catalogue.row
    simp [c]
  refine ⟨c,rfl,?_,?_,?_⟩
  · rw [hc]
    exact Finset.prod_congr rfl fun i _ => ((b i).card d).trans (hm i)
  · rw [hc]
    exact he
  · rw [hc]
    exact hp

end Networks.ICSum
