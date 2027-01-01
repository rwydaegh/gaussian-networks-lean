import Networks.EnumOuterBook
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A Hamming ball is covered by one cylinder for each possible set of corrupted
coordinates. A maximal separated subset of any finite set covers that set by
such balls.
-/

noncomputable section

namespace Networks.Enum

open Finset

variable {M : Type} [Fintype M] [DecidableEq M] {B : ℕ}

private def cylinder (x : Fin B → M) (s : Finset (Fin B)) : Finset (Fin B → M) :=
  univ.filter fun y => ∀ i ∉ s, y i = x i

private theorem cylinder_card (x : Fin B → M) (s : Finset (Fin B)) :
    (cylinder x s).card ≤ (Fintype.card M) ^ s.card := by
  let f (y : Fin B → M) (i : ↥s) := y i.1
  have h : (cylinder x s).card ≤ (univ : Finset (↥s → M)).card := by
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
    intro y hy z hz h
    funext i
    by_cases hi : i ∈ s
    · exact congrFun h (⟨i,hi⟩ : ↥s)
    · exact ((mem_filter.mp hy).2 i hi).trans ((mem_filter.mp hz).2 i hi).symm
  simpa only [card_univ, Fintype.card_fun, Fintype.card_coe] using h

def wordBall (x : Fin B → M) (r : ℕ) : Finset (Fin B → M) :=
  univ.filter fun y => hammingDist y x ≤ r

/-- This coarse bound costs at most one bit per outer symbol, regardless
of the inner alphabet size. -/
theorem wordBall_card [Nonempty M] (x : Fin B → M) (r : ℕ) :
    (wordBall x r).card ≤ 2 ^ B * (Fintype.card M) ^ r := by
  let masks := (univ : Finset (Finset (Fin B))).filter (fun s => s.card ≤ r)
  have hc : masks.card ≤ 2 ^ B := by
    simpa only [card_univ, Fintype.card_finset, Fintype.card_fin] using
      (card_filter_le (univ : Finset (Finset (Fin B))) (fun s => s.card ≤ r))
  have hs : wordBall x r ⊆ masks.biUnion (cylinder x) := by
    intro y hy
    refine mem_biUnion.mpr ⟨univ.filter (fun i => y i ≠ x i),
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, ?_⟩
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    exact of_not_not fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul masks (cylinder x)
    ((Fintype.card M) ^ r) ?_).trans (Nat.mul_le_mul_right _ hc))
  intro s hs
  exact (cylinder_card x s).trans (Nat.pow_le_pow_right (Fintype.card_pos (α := M))
    (mem_filter.mp hs).2)

private theorem maximal_sep (g : Finset (Fin B → M)) (r : ℕ) :
    ∃ c : Finset (Fin B → M), c ⊆ g ∧
      (c : Set (Fin B → M)).Pairwise (fun x y => r < hammingDist x y) ∧
      g ⊆ c.biUnion (fun x => wordBall x r) := by
  classical
  let sep (c : Finset (Fin B → M)) :=
    (c : Set (Fin B → M)).Pairwise (fun x y => r < hammingDist x y)
  let family := g.powerset.filter sep
  have ne : family.Nonempty := ⟨∅, by simp [family, sep]⟩
  obtain ⟨c, hc, hmax⟩ := family.exists_max_image Finset.card ne
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hc
  replace hsub := mem_powerset.mp hsub
  refine ⟨c, hsub, hsep, ?_⟩
  intro x hx
  by_contra h
  have hfar (y) (hy : y ∈ c) : r < hammingDist x y :=
    lt_of_not_ge fun hxy => h (mem_biUnion.mpr
      ⟨y, hy, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
  have hxc : x ∉ c := by
    intro hu
    simpa only [hammingDist_self, Nat.not_lt_zero] using hfar x hu
  have hnew : insert x c ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub), ?_⟩
    unfold sep
    rw [coe_insert]
    exact Set.Pairwise.insert hsep fun y hy _ =>
      ⟨hfar y hy, by rw [hammingDist_comm]; exact hfar y hy⟩
  have hle := hmax _ hnew
  rw [card_insert_of_notMem hxc] at hle
  exact Nat.not_succ_le_self _ hle

/-- Packing works after deleting an arbitrary set of bad words. -/
theorem pack_good [Nonempty M] {g : Finset (Fin B → M)} (hg : g.Nonempty) (r : ℕ) :
    ∃ c : Finset (Fin B → M), c.Nonempty ∧ c ⊆ g ∧
      (c : Set (Fin B → M)).Pairwise (fun x y => r < hammingDist x y) ∧
      g.card ≤ c.card * (2 ^ B * (Fintype.card M) ^ r) := by
  obtain ⟨c, hsub, hsep, hcov⟩ := maximal_sep g r
  have hcard := (card_le_card hcov).trans
    (card_biUnion_le_card_mul c (fun x => wordBall x r) _ (fun x _ => wordBall_card x r))
  have hpos := (card_pos.mpr hg).trans_le hcard
  exact ⟨c, card_pos.mp (Nat.pos_of_mul_pos_right hpos), hsub, hsep, hcard⟩

end Networks.Enum
