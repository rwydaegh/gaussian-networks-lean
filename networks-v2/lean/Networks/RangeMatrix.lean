import Networks.RangeGridEnum
import Networks.MatrixAdmission
import Networks.MatrixBound
import Networks.MatrixConvex
import Networks.DoveVector
import Networks.PackingPrice

/-! The enumerable program body, grouped words and one finite packing. -/

noncomputable section
namespace Networks.Range
open Capacity MatrixTruncate Dove
open scoped Matrix Matrix.Norms.Frobenius

variable {d k : ℕ} {V J : Type} [Fintype J]

/-- Every convex combination, and every limit of such combinations, stays
in the closed coordinate box. -/
theorem enumerated_unit {K : Set (Fin d → ℝ)} (hK : MatrixAdmission.Enumerated K) :
    ∀ x ∈ K, ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  obtain ⟨g,_,hg,rfl⟩ := hK
  have hsub : Set.range (fun i j => ((g i j).val : ℝ)) ⊆
      Set.Icc (0 : Fin d → ℝ) 1 := by
    rintro _ ⟨i,rfl⟩
    constructor
    · intro j
      change (0 : ℝ) ≤ (g i j).val
      exact_mod_cast (hg i j).1
    · intro j
      change ((g i j).val : ℝ) ≤ 1
      exact_mod_cast (hg i j).2
  have hc : closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ))) ⊆
      Set.Icc (0 : Fin d → ℝ) 1 :=
    (isClosed_Icc.closure_subset_iff).mpr (convexHull_min hsub (convex_Icc 0 1))
  exact fun _ hx j => ⟨(hc hx).1 j,(hc hx).2 j⟩

theorem realizes_of_stable (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (g : ℕ → Fin d → QCode)
    (hK : K = closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ))))
    (hs : S.Stable K)
    (happrox : ∀ i, S.Approaches (fun j => ((g i j).val : ℝ))) :
    S.Realizes K := by
  refine ⟨hs,?_⟩
  rw [hK]
  apply S.approaches_closure_convexHull
  rintro _ ⟨i,rfl⟩
  exact happrox i

/-- The admitted words are precisely the grouped prefixes of the given
rational generators. No further hypothesis on points of the closed hull
is needed for either direction. -/
theorem realizes_enumerated (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (g : ℕ → Fin d → QCode) (hcube : ∀ i j, (g i j).val ∈ Set.Icc (0 : ℚ) 1)
    (hK : K = closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ))))
    (p : ℕ) (D Croot Clevel : ℝ) (hb : 2 < base k) (hD : 2 * D ^ 2 < base k)
    (hCroot : 0 ≤ Croot) (hClevel : 0 ≤ Clevel)
    (hassign : ∀ (N : ℕ), 0 < N → ∀ X : V → Mat N, S.Valid X →
      ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ),
        LevelEstimates (fun n w => ∃ i, MatrixAdmission.word k n (g i) = w) f μ e ∧
          (∀ j, |(X (S.reward j)).trace / N - 2 * f 0 j| ≤ Croot * (S.defect X / N)) ∧
          |2 * (∑ w, μ 0 w) - 1| ≤ Croot * (S.defect X / N) ∧
          (∀ n, e n ≤ Clevel * ((n : ℝ) + 1) ^ p * D ^ (2 * n + 2) * (S.defect X / N)))
    (happrox : ∀ i, S.Approaches (fun j => ((g i j).val : ℝ))) :
    S.Realizes K := by
  refine realizes_of_stable S K g hK ?_ happrox
  refine stable_of_enumerated_words S K (fun i j => ((g i j).val : ℝ))
    (fun n i => MatrixAdmission.word k n (g i)) ?_ ?_
    (fun _ i => MatrixAdmission.word_prefix (g i))
    (fun n i => MatrixAdmission.in_cube (g i) (hcube i) k n)
    p D Croot Clevel hb hD hCroot hClevel hassign
  · intro i
    rw [hK]
    exact subset_closure (subset_convexHull ℝ _ (Set.mem_range_self i))
  · intro i j
    exact ⟨by exact_mod_cast (hcube i j).1, by exact_mod_cast (hcube i j).2⟩

/-- Polynomial envelope version of the grouped-word estimate. -/
theorem realizes_poly (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (g : ℕ → Fin d → QCode) (hcube : ∀ i j, (g i j).val ∈ Set.Icc (0 : ℚ) 1)
    (hK : K = closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ))))
    (hk : 2 * (256 : ℝ) ^ 2 < base k) (Croot : ℝ) (hCroot : 0 ≤ Croot)
    (a : ℕ → ℝ) (ha : MatrixBound.Poly a)
    (hassign : ∀ (N : ℕ), 0 < N → ∀ X : V → Mat N, S.Valid X →
      ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ),
        LevelEstimates (fun n w => ∃ i, MatrixAdmission.word k n (g i) = w) f μ e ∧
          (∀ j, |(X (S.reward j)).trace / N - 2 * f 0 j| ≤ Croot * (S.defect X / N)) ∧
          |2 * (∑ w, μ 0 w) - 1| ≤ Croot * (S.defect X / N) ∧
          (∀ n, e n ≤ a n * (256 : ℝ) ^ (2 * n) * (S.defect X / N)))
    (happrox : ∀ i, S.Approaches (fun j => ((g i j).val : ℝ))) :
    S.Realizes K := by
  refine realizes_of_stable S K g hK ?_ happrox
  refine MatrixBound.stable_of_poly S K (fun i j => ((g i j).val : ℝ))
    (fun n i => MatrixAdmission.word k n (g i)) ?_ ?_
    (fun _ i => MatrixAdmission.word_prefix (g i))
    (fun n i => MatrixAdmission.in_cube (g i) (hcube i) k n)
    hk Croot hCroot a ha hassign
  · intro i
    rw [hK]
    exact subset_closure (subset_convexHull ℝ _ (Set.mem_range_self i))
  · intro i j
    exact ⟨by exact_mod_cast (hcube i j).1, by exact_mod_cast (hcube i j).2⟩

theorem programBody9_enumerated : MatrixAdmission.Enumerated programBody9 :=
  programBody9_enumerable

theorem packed_of_realizes [NeZero d] [Fintype V] (S : MatrixBody.System d V J)
    {K : Set (Fin d → ℝ)} (hs : S.Realizes K) : Price.PackedBody K := by
  classical
  obtain ⟨hu,hl⟩ := S.compile_of_realizes hs
  exact Packing.price_supported S.compiled S.answer K hu hl

/-- Apply the grouped-word construction to the specific effective grid.
The matrix system can depend on the enumeration but not on the target. -/
theorem packed_program_of_enumerated
    (h : ∀ g : ℕ → Fin 9 → QCode, (∀ j, Computable (fun i => g i j)) →
      (∀ i j, (g i j).val ∈ Set.Icc (0 : ℚ) 1) →
      ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System 9 V J),
        S.Realizes (closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ))))) :
    Price.PackedBody programBody9 := by
  obtain ⟨g,hg,hc,he⟩ := programBody9_enumerable
  obtain ⟨V,J,hV,hJ,S,hs⟩ := h g hg hc
  rw [he]
  exact packed_of_realizes S hs

end Networks.Range

#print axioms Networks.Range.realizes_enumerated
#print axioms Networks.Range.packed_program_of_enumerated

