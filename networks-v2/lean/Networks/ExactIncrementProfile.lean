import Networks.ExactObs
import Networks.ExactAccounting

/-! The accounting total is the gate total correlation per channel use. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory
open Accounting
open scoped Classical

private theorem marginalSum_range {ι κ : Type} [Fintype ι] [Fintype κ] (q : ι → ℝ)
    (f : κ → ι) (hf : Function.Injective f) :
    Profile.marginalSum q (Set.range f) = ∑ i, q (f i) := by
  classical
  letI : DecidablePred (fun i : ι => i ∈ Set.range f) := Classical.decPred _
  unfold Profile.marginalSum
  calc
    _ = ∑ i ∈ Finset.univ.filter (· ∈ Set.range f), q i :=
      (Finset.sum_filter (s := Finset.univ) (· ∈ Set.range f) q).symm
    _ = ∑ i ∈ Finset.univ.image f, q i := by
      congr 1
      ext
      simp
    _ = _ := Finset.sum_image fun _ _ _ _ h => hf h

private theorem marginalSum_union {ι : Type} [Fintype ι] (q : ι → ℝ) {S T : Set ι}
    (h : Disjoint S T) :
    Profile.marginalSum q (S ∪ T) = Profile.marginalSum q S + Profile.marginalSum q T := by
  simpa only [Set.disjoint_iff_inter_eq_empty.mp h, Profile.marginalSum_empty, add_zero] using
    Profile.marginalSum_modular q S T

private theorem marginalSum_all_gates {k : ℕ} (q : Obs k k → ℝ) :
    Profile.marginalSum q gates =
      q .j + (∑ i, ∑ t, q (.b t i)) + (∑ t, ∑ i, q (.a t i)) := by
  let ra : Fin k × Fin k → Obs k k := fun p => .a p.1 p.2
  let rb : Fin k × Fin k → Obs k k := fun p => .b p.2 p.1
  have ha : (⋃ t, row t : Set (Obs k k)) = Set.range ra := by
    ext x
    simp only [row, A, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, ra]
    exact ⟨fun ⟨t, i, h⟩ => ⟨(t, i), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩
  have hb : (⋃ i, col i : Set (Obs k k)) = Set.range rb := by
    ext x
    simp only [col, B, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, rb]
    exact ⟨fun ⟨i, t, h⟩ => ⟨(i, t), h.symm⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h.symm⟩⟩
  have hai : Function.Injective ra := by
    intro x y h
    simp only [ra, Obs.a.injEq] at h
    exact Prod.ext h.1 h.2
  have hbi : Function.Injective rb := by
    intro x y h
    simp only [rb, Obs.b.injEq] at h
    exact Prod.ext h.2 h.1
  have hdisA : Disjoint (J ∪ Set.range rb) (Set.range ra) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hy with ⟨a, rfl⟩
    simp [J, ra, rb] at hx
  have hdisB : Disjoint J (Set.range rb) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hy with ⟨b, rfl⟩
    simp [J, rb] at hx
  rw [gates, side, ha, hb, marginalSum_union q hdisA, marginalSum_union q hdisB,
    J, Profile.marginalSum_singleton, marginalSum_range q ra hai, marginalSum_range q rb hbi,
    ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product]

theorem profile_total_eq_rate {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (g : ℚ) (c : RelayCode (Node k (Fin k)) n)
    (hn : 0 < (n : ℝ)) (hf : FiniteTC H G g c) :
    total (KL.profile (law H G g c) (marginal H G g c) hn hf) = KL.rate (law H G g c) n gates := by
  unfold total
  simp only [A, B, J, KL.profile_singleton]
  rw [KL.profile_H, marginalSum_all_gates]
  ring

end Networks.Exact.Phys
