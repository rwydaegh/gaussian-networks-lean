import Networks.MatrixTruncate
import Networks.MatrixBody

/-! Passage from normalized level estimates to stability in ambient trace units. -/

noncomputable section

namespace Networks.MatrixTruncate

open Networks.Dove
open scoped BigOperators Matrix Matrix.Norms.Frobenius

private theorem abs_unit_dot_le {d : ℕ} (s x : Fin d → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : |dot s x| ≤ l1 s := by
  simpa only [mul_one] using abs_dot_le s x 1 fun j => by
    rw [abs_of_nonneg (hx j).1]
    exact (hx j).2

/-- Normalized level estimates with a uniform polynomial error envelope give
stability for all supporting inequalities of the body. The witness for each
admitted cube is a point in the body and in the unit cube. -/
theorem stable_of_levelEstimates {d k : ℕ} {V J : Type} [Fintype J]
    (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (W : ∀ n, Word d k n → Prop)
    (hprefix : ∀ n (w : Word d k (n + 1)), W (n + 1) w → W n (prefixWord w))
    (hpoint : ∀ n (w : Word d k n), W n w →
      ∃ x ∈ K, InCube w x ∧ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (hunitWitness : ∃ x ∈ K, ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (p : ℕ) (D Croot Clevel : ℝ) (hb : 2 < base k) (hD : 2 * D ^ 2 < base k)
    (hCroot : 0 ≤ Croot) (hClevel : 0 ≤ Clevel)
    (hassign : ∀ (N : ℕ), 0 < N → ∀ X : V → Mat N, S.Valid X →
      ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ),
        LevelEstimates W f μ e ∧
          (∀ j, |(X (S.reward j)).trace / N - 2 * f 0 j| ≤ Croot * (S.defect X / N)) ∧
          |2 * (∑ w, μ 0 w) - 1| ≤ Croot * (S.defect X / N) ∧
          (∀ n, e n ≤ Clevel * ((n : ℝ) + 1) ^ p * D ^ (2 * n + 2) * (S.defect X / N))) :
    S.Stable K := by
  let C := supportConstant k p D Croot Clevel
  refine ⟨C, supportConstant_nonneg k p D Croot Clevel hCroot hClevel, ?_⟩
  intro N hN X hX s H hH
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨f, μ, e, hLevel, hroot, hmass, herr⟩ := hassign N hN X hX
  let H' := min H (l1 s)
  have hH' : |H'| ≤ l1 s := by
    obtain ⟨x, hx, hunit⟩ := hunitWitness
    have hl := (abs_le.mp (abs_unit_dot_le s x hunit)).1
    have hHx : dot s x ≤ H := hH x hx
    refine abs_le.mpr ⟨le_min (hl.trans hHx) ?_, min_le_right _ _⟩
    linarith [l1_nonneg s]
  have hcube (n : ℕ) (w : Word d k n) (hw : W n w) :
      ∃ x, InCube w x ∧ dot s x ≤ H' := by
    obtain ⟨x, hx, hcube, hunit⟩ := hpoint n w hw
    exact ⟨x, hcube, le_min (hH x hx) (abs_le.mp (abs_unit_dot_le s x hunit)).2⟩
  have hη : 0 ≤ S.defect X / (N : ℝ) := by
    apply div_nonneg _ hN'.le
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  let δ := Real.sqrt (S.defect X / (N : ℝ))
  have hsq : δ ^ 2 = S.defect X / (N : ℝ) := Real.sq_sqrt hη
  let R (j : Fin d) : ℝ := (X (S.reward j)).trace / N
  have hbound := support_bound hLevel hb s R H' hH' hprefix hcube p D Croot Clevel δ hD
    (by simpa only [hsq] using hroot) (by simpa only [hsq] using hmass)
    (by simpa only [hsq] using herr)
  have hR : dot s R = (∑ j, s j * (X (S.reward j)).trace) / N := by
    simp only [dot, R, div_eq_mul_inv, Finset.sum_mul, ← mul_assoc]
  rw [hR, hsq] at hbound
  have hambient := (div_le_iff₀ hN').mp hbound
  change (∑ j, s j * (X (S.reward j)).trace) ≤
    (H' + C * l1 s * (S.defect X / N)) * N at hambient
  have he : (H' + C * l1 s * (S.defect X / N)) * N =
      (N : ℝ) * H' + C * l1 s * S.defect X := by
    rw [add_mul, mul_assoc (C * l1 s), div_mul_cancel₀ _ hN'.ne', mul_comm H']
  rw [he] at hambient
  change (∑ j, s j * (X (S.reward j)).trace) ≤ (N : ℝ) * H + C * l1 s * S.defect X
  have hmin : H' ≤ H := min_le_left _ _
  have hmul := mul_le_mul_of_nonneg_left hmin hN'.le
  linarith only [hambient, hmul]


/-- Specialize stability to the language formed by the grouped prefixes of
the enumerated points. Each admitted word comes with one of those points. -/
theorem stable_of_enumerated_words {d k : ℕ} {V J : Type} [Fintype J]
    (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (point : ℕ → Fin d → ℝ) (word : ∀ n, ℕ → Word d k n)
    (hmem : ∀ i, point i ∈ K) (hunit : ∀ i j, point i j ∈ Set.Icc (0 : ℝ) 1)
    (hprefix : ∀ n i, prefixWord (word (n + 1) i) = word n i)
    (hcube : ∀ n i, InCube (word n i) (point i))
    (p : ℕ) (D Croot Clevel : ℝ) (hb : 2 < base k) (hD : 2 * D ^ 2 < base k)
    (hCroot : 0 ≤ Croot) (hClevel : 0 ≤ Clevel)
    (hassign : ∀ (N : ℕ), 0 < N → ∀ X : V → Mat N, S.Valid X →
      ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ),
        LevelEstimates (fun n w => ∃ i, word n i = w) f μ e ∧
          (∀ j, |(X (S.reward j)).trace / N - 2 * f 0 j| ≤ Croot * (S.defect X / N)) ∧
          |2 * (∑ w, μ 0 w) - 1| ≤ Croot * (S.defect X / N) ∧
          (∀ n, e n ≤ Clevel * ((n : ℝ) + 1) ^ p * D ^ (2 * n + 2) * (S.defect X / N))) :
    S.Stable K := by
  refine stable_of_levelEstimates S K (fun n w => ∃ i, word n i = w) ?_ ?_ ?_
    p D Croot Clevel hb hD hCroot hClevel hassign
  · rintro n _ ⟨i, rfl⟩
    exact ⟨i, (hprefix n i).symm⟩
  · rintro n _ ⟨i, rfl⟩
    exact ⟨point i, hmem i, hcube n i, hunit i⟩
  · exact ⟨point 0, hmem 0, hunit 0⟩

end Networks.MatrixTruncate

#print axioms Networks.MatrixTruncate.stable_of_levelEstimates

#print axioms Networks.MatrixTruncate.stable_of_enumerated_words
