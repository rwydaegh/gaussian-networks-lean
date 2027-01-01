import Capacity.SOSAlgebra
import Capacity.SLGenerators

/-! Quadratic expansions of the certificate rows and the generator Laplacian. -/
namespace Capacity.SOSQuad

open scoped BigOperators MonoidAlgebra
open SLGenerators
open MonoidAlgebra (single singleAddHom)

abbrev I := Fin 121
abbrev K := Fin 112

noncomputable section

/-- A row of the Gram factor interpreted in the rational group ring. -/
def q (b : I → SLZ) (a : K → I → ℚ) (k : K) : ℚ[SLZ] :=
  ∑ i, single (b i) (a k i)

private def reverseAddHom : ℚ[SLZ] →+ ℚ[SLZ] where
  toFun := SOSAlgebra.reverse
  map_zero' := by simp [SOSAlgebra.reverse]
  map_add' x y := by
    simp only [SOSAlgebra.reverse, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
      MonoidAlgebra.ofCoeff_add]

private theorem reverse_single (g : SLZ) (c : ℚ) :
    SOSAlgebra.reverse (single g c) = single g⁻¹ c := by
  simp only [SOSAlgebra.reverse, MonoidAlgebra.coeff_single,
    Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single]

private theorem reverse_sum_single {α : Type*} (T : Finset α) (b : α → SLZ) (c : α → ℚ) :
    SOSAlgebra.reverse (∑ i ∈ T, single (b i) (c i)) = ∑ i ∈ T, single (b i)⁻¹ (c i) := by
  change reverseAddHom (∑ i ∈ T, single (b i) (c i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => reverse_single (b i) (c i)

private theorem mul_rows (b : I → SLZ) (c d : I → ℚ) :
    (∑ i, single (b i)⁻¹ (c i)) * (∑ j, single (b j) (d j)) =
      ∑ i, ∑ j, single ((b i)⁻¹ * b j) (c i * d j) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single]

theorem gram (b : I → SLZ) (a : K → I → ℚ) :
    (∑ k, SOSAlgebra.reverse (q b a k) * q b a k) =
      ∑ i, ∑ j, single ((b i)⁻¹ * b j) (∑ k, a k i * a k j) := by
  simp only [q, reverse_sum_single, mul_rows]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (map_sum (singleAddHom ((b i)⁻¹ * b j)) _ _).symm

/-- The Laplacian coefficient at a basis index. -/
def lap (i : ℕ) : ℤ := if i = 0 then 12 else if i ≤ 12 then -1 else 0

private def step : Fin 12 ↪ I where
  toFun i := ⟨i.val + 1, by omega⟩
  inj' i j h := by
    apply Fin.ext
    have := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at this
    omega

private theorem delta_eq (b : I → SLZ) (h0 : b 0 = 1)
    (hs : Finset.univ.image (b ∘ step) = S) :
    (∑ i : I, single (b i) (lap i.val : ℚ)) = SOSAlgebra.delta S := by
  classical
  have hstep : ∀ i : Fin 12, 0 < (step i).val ∧ (step i).val ≤ 12 := by
    intro i
    change 0 < i.val + 1 ∧ i.val + 1 ≤ 12
    omega
  have hzero : (0 : I) ∉ Finset.univ.map step := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have := (hstep i).1
    rw [hi] at this
    exact (Nat.not_lt_zero 0) this
  have hcover : ∀ i : I, i ∉ insert 0 (Finset.univ.map step) → 12 < i.val := by
    intro i hi
    by_contra! h
    apply hi
    rw [Finset.mem_insert, Finset.mem_map]
    by_cases hz : i.val = 0
    · exact Or.inl (Fin.ext hz)
    · refine Or.inr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
  have hinj : Set.InjOn (b ∘ step) (Finset.univ : Finset (Fin 12)) := by
    apply Finset.card_image_iff.mp
    rw [hs, card_S]
    simp
  calc
    (∑ i : I, single (b i) (lap i.val : ℚ)) =
        ∑ i ∈ insert 0 (Finset.univ.map step), single (b i) (lap i.val : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      have ht := hcover i hi
      simp [lap, Nat.ne_of_gt (by omega : 0 < i.val), Nat.not_le_of_lt ht]
    _ = single 1 12 + ∑ i : Fin 12, single ((b ∘ step) i) (-1) := by
      rw [Finset.sum_insert hzero, Finset.sum_map, h0]
      congr 1
    _ = single 1 12 + ∑ s ∈ S, single s (-1) := by
      rw [← hs, Finset.sum_image hinj]
    _ = SOSAlgebra.delta S := by
      rw [SOSAlgebra.delta, Finset.sum_sub_distrib, Finset.sum_const, card_S]
      simp only [MonoidAlgebra.single_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      congr 1
      change singleAddHom (1 : SLZ) (12 : ℚ) = 12 • singleAddHom (1 : SLZ) (1 : ℚ)
      rw [← map_nsmul]
      norm_num

private theorem reverse_delta : SOSAlgebra.reverse (SOSAlgebra.delta S) = SOSAlgebra.delta S := by
  have hinv : (∑ s ∈ S, single s⁻¹ (1 : ℚ)) = ∑ s ∈ S, single s (1 : ℚ) := by
    exact Finset.sum_nbij' Inv.inv Inv.inv inv_mem_S inv_mem_S
      (fun s _ => inv_inv s) (fun s _ => inv_inv s) (fun _ _ => rfl)
  rw [SOSAlgebra.delta, Finset.sum_sub_distrib]
  change reverseAddHom (_ - _) = _
  rw [map_sub]
  change SOSAlgebra.reverse _ - SOSAlgebra.reverse _ = _
  simp only [Finset.sum_const, card_S]
  change reverseAddHom (12 • (1 : ℚ[SLZ])) - SOSAlgebra.reverse _ = _
  rw [map_nsmul, reverse_sum_single, hinv]
  congr 2
  change SOSAlgebra.reverse (single (1 : SLZ) 1) = single 1 1
  rw [reverse_single, inv_one]

theorem target (b : I → SLZ) (h0 : b 0 = 1)
    (hs : Finset.univ.image (fun i : Fin 12 => b ⟨i.val + 1, by omega⟩) = S) :
    SOSAlgebra.delta S * SOSAlgebra.delta S - single 1 (561 / 2000) * SOSAlgebra.delta S =
      ∑ i : I, ∑ j : I, single ((b i)⁻¹ * b j)
        (((lap i.val : ℚ) - (if i.val = 0 then (561 / 2000 : ℚ) else 0)) * (lap j.val : ℚ)) := by
  have hlap := delta_eq b h0 hs
  have hinv : (∑ i : I, single (b i)⁻¹ (lap i.val : ℚ)) = SOSAlgebra.delta S := by
    rw [← reverse_sum_single, hlap, reverse_delta]
  have hshift : (∑ i : I, single (b i)⁻¹ (if i.val = 0 then (561 / 2000 : ℚ) else 0)) =
      single 1 (561 / 2000) := by
    rw [Finset.sum_eq_single (0 : I)]
    · simp [h0]
    · intro i _ hi
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hv]
    · simp
  have hleft : (∑ i : I, single (b i)⁻¹
        ((lap i.val : ℚ) - (if i.val = 0 then (561 / 2000 : ℚ) else 0))) =
      SOSAlgebra.delta S - single 1 (561 / 2000) := by
    simp only [← MonoidAlgebra.singleAddHom_apply, map_sub, Finset.sum_sub_distrib]
    simp only [MonoidAlgebra.singleAddHom_apply, hinv, hshift]
  rw [← mul_rows, hleft, hlap, sub_mul]

end
end Capacity.SOSQuad
