import Networks.MatrixClock
import Networks.Gram
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Round and localize the clock spectrum in a common eigenbasis. -/

noncomputable section

namespace Networks.MatrixClock

open Matrix
open scoped Matrix Matrix.Norms.Frobenius Topology

def dyadicSpectrum : Set ℝ := insert 0 (Set.range dyadic)

def dyadicDistance (x : ℝ) : ℝ := Metric.infDist x dyadicSpectrum

theorem dyadicSpectrum_compact : IsCompact dyadicSpectrum := by
  have h : Filter.Tendsto dyadic Filter.atTop (𝓝 0) := by
    unfold dyadic
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact h.isCompact_insert_range

private theorem dyadicSpectrum_nonempty : dyadicSpectrum.Nonempty := ⟨0, by simp [dyadicSpectrum]⟩

private theorem one_mem_dyadicSpectrum : (1 : ℝ) ∈ dyadicSpectrum :=
  Set.mem_insert_of_mem _ ⟨0, dyadic_zero⟩

theorem exists_nearest_dyadic (x : ℝ) :
    ∃ r ∈ dyadicSpectrum, dyadicDistance x = |x - r| := by
  simpa only [dyadicDistance, Real.dist_eq] using dyadicSpectrum_compact.exists_infDist_eq_dist
    dyadicSpectrum_nonempty x

theorem dyadicDistance_lipschitz (x y : ℝ) :
    |dyadicDistance x - dyadicDistance y| ≤ |x - y| := by
  rw [← Real.dist_eq, ← Real.dist_eq]
  exact (Metric.lipschitz_infDist_pt (s := dyadicSpectrum)).dist_le_mul x y |>.trans_eq (one_mul _)

@[simp] theorem dyadicDistance_one : dyadicDistance 1 = 0 :=
  Metric.infDist_zero_of_mem one_mem_dyadicSpectrum

private theorem dyadicDistance_le {x r : ℝ} (hr : r ∈ dyadicSpectrum) :
    dyadicDistance x ≤ |x - r| := by
  simpa only [dyadicDistance, Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := x) hr

private theorem half_mem_dyadicSpectrum {r : ℝ} (hr : r ∈ dyadicSpectrum) :
    r / 2 ∈ dyadicSpectrum := by
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨k, rfl⟩
  · simp [dyadicSpectrum]
  · apply Set.mem_insert_of_mem
    refine ⟨k + 1, ?_⟩
    rw [dyadic_succ]
    ring

private theorem double_mem_dyadicSpectrum {r : ℝ} (hr : r ∈ dyadicSpectrum) (hne : r ≠ 1) :
    2 * r ∈ dyadicSpectrum := by
  rcases Set.mem_insert_iff.mp hr with rfl | ⟨k, rfl⟩
  · simp [dyadicSpectrum]
  · cases k with
    | zero => exact (hne dyadic_zero).elim
    | succ k =>
      apply Set.mem_insert_of_mem
      refine ⟨k, ?_⟩
      rw [dyadic_succ]
      ring

/-- The distance to the dyadic spectrum is homogeneous on the lower half of the clock. -/
theorem dyadicDistance_double (x : ℝ) (hx : x ≤ 1 / 2) :
    dyadicDistance (2 * x) = 2 * dyadicDistance x := by
  obtain ⟨r, hr, hround⟩ := exists_nearest_dyadic x
  obtain ⟨u, hu, huRound⟩ := exists_nearest_dyadic (2 * x)
  refine le_antisymm ?_ ?_
  · by_cases h : r = 1
    · have h₁ := dyadicDistance_le (x := 2 * x) one_mem_dyadicSpectrum
      rw [h, abs_of_nonpos (by linarith)] at hround
      rw [abs_of_nonpos (by linarith)] at h₁
      linarith
    · calc
        dyadicDistance (2 * x) ≤ |2 * x - 2 * r| :=
          dyadicDistance_le (double_mem_dyadicSpectrum hr h)
        _ = 2 * dyadicDistance x := by
          rw [← mul_sub, abs_mul, hround, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · calc
      2 * dyadicDistance x ≤ 2 * |x - u / 2| :=
        mul_le_mul_of_nonneg_left (dyadicDistance_le (half_mem_dyadicSpectrum hu)) (by norm_num)
      _ = dyadicDistance (2 * x) := by
        rw [huRound, show 2 * x - u = 2 * (x - u / 2) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

variable {N : ℕ}

private theorem diagonal_distance (a b : Fin N → ℝ)
    (h : ∀ i, dyadicDistance (a i) = |a i - b i|) :
    ‖diagonal a - diagonal b‖ = ‖diagonal (dyadicDistance ∘ a)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diagonal_sub, Matrix.frobenius_norm_diagonal, Matrix.frobenius_norm_diagonal]
  simp only [PiLp.norm_sq_eq_of_L2, Function.comp_apply, Real.norm_eq_abs]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, abs_abs]

/-- In a clock eigenbasis, a single isometric branch on the nonroot space
controls the Frobenius cost of rounding all eigenvalues at once. -/
theorem exists_dyadic_rounding (a : Fin N → ℝ) (V : Mat N)
    (hs : ∀ i, a i = 1 ∨ a i ≤ 1 / 2)
    (hV : Contraction V)
    (hg : Vᵀ * V = 1 - spectralIndicator a 1)
    (hS : V * (1 - spectralIndicator a 1) = V) :
    ∃ b : Fin N → ℝ, (∀ i, b i ∈ dyadicSpectrum) ∧
      (∀ i, a i = 1 ↔ b i = 1) ∧
      ‖diagonal a - diagonal b‖ ≤ ‖diagonal a * V - V * diagonal (fun i => 2 * a i)‖ := by
  let S := (1 : Mat N) - spectralIndicator a 1
  let G := diagonal (dyadicDistance ∘ a)
  let G₂ := diagonal (fun i => dyadicDistance (2 * a i))
  have hsdiag : S = diagonal (fun i => if a i = 1 then 0 else 1) := by
    dsimp [S, spectralIndicator]
    rw [← diagonal_one, diagonal_sub]
    congr 1
    funext i
    by_cases h : a i = 1 <;> simp [h]
  have hsG : S * G = G := by
    dsimp only [G]
    rw [hsdiag, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : a i = 1 <;> simp [h, Function.comp_apply]
  have hsG₂ : S * G₂ = (2 : ℝ) • G := by
    dsimp only [G, G₂]
    rw [hsdiag, diagonal_mul_diagonal, ← diagonal_smul]
    congr 1
    funext i
    rcases hs i with hi | hi
    · simp [hi, Function.comp_apply]
    · have hne : a i ≠ 1 := by linarith
      simp [hne, dyadicDistance_double _ hi, Function.comp_apply]
  have hvG : ‖V * G‖ = ‖G‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace,
      conjTranspose_mul, conjTranspose_eq_transpose_of_trivial V, mul_assoc,
      ← mul_assoc Vᵀ V G, hg, hsG]
  have hvG₂ : V * G₂ = (2 : ℝ) • (V * G) := by
    calc
      V * G₂ = (V * S) * G₂ := by rw [hS]
      _ = (2 : ℝ) • (V * G) := by rw [mul_assoc, hsG₂, mul_smul_comm]
  have he : ‖G * V - V * G₂‖ ≤ ‖diagonal a * V - V * diagonal (fun i => 2 * a i)‖ :=
    diagonal_lipschitz_intertwine V a _ dyadicDistance dyadicDistance_lipschitz
  have hnorm : ‖V * G₂‖ = 2 * ‖G‖ := by
    rw [hvG₂, norm_smul, hvG, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hgV := mul_right_le hV G
  have hb : ∀ i, ∃ r ∈ dyadicSpectrum, (a i = 1 ↔ r = 1) ∧ dyadicDistance (a i) = |a i - r| := by
    intro i
    by_cases hi : a i = 1
    · exact ⟨1, one_mem_dyadicSpectrum, by simp [hi], by simp [hi]⟩
    · obtain ⟨r, hr, he⟩ := exists_nearest_dyadic (a i)
      refine ⟨r, hr, ⟨fun hc => (hi hc).elim, ?_⟩, he⟩
      intro h
      obtain ha := (hs i).resolve_left hi
      have hhalf : (1 / 2 : ℝ) ∈ dyadicSpectrum :=
        Set.mem_insert_of_mem _ ⟨1, by norm_num [dyadic]⟩
      have hdist := dyadicDistance_le (x := a i) hhalf
      rw [he, h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hdist
      linarith
  choose b hb hb₁ hbDist using hb
  refine ⟨b, hb, hb₁, ?_⟩
  rw [diagonal_distance a b hbDist]
  have htri := norm_sub_le (G * V) (G * V - V * G₂)
  rw [sub_sub_cancel, hnorm] at htri
  change ‖G‖ ≤ _
  linarith

private theorem dyadicSpectrum_cases {x : ℝ} (hx : x ∈ dyadicSpectrum) :
    x = 0 ∨ x = 2 ∨ ∃ k, x = dyadic k := by
  rcases Set.mem_insert_iff.mp hx with h | ⟨k, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨k, h.symm⟩)

/-- A local letter has a small level commutator after the spectral rounding. -/
theorem dyadic_commutator (a : Fin N → ℝ) (ha : ∀ i, a i ∈ dyadicSpectrum)
    (X : Mat N) (l : ℕ) :
    ‖spectralIndicator a (dyadic l) * X - X * spectralIndicator a (dyadic l)‖ ≤
      (2 : ℝ) ^ (l + 1) * ‖diagonal a * X - X * diagonal a‖ :=
  dyadic_intertwine X a a l (fun i => dyadicSpectrum_cases (ha i))
    (fun i => dyadicSpectrum_cases (ha i))

/-- A doubling shift intertwines adjacent spectral levels of a rounded clock. -/
theorem dyadic_shift (a : Fin N → ℝ) (ha : ∀ i, a i ∈ dyadicSpectrum)
    (V : Mat N) (l : ℕ) :
    ‖spectralIndicator a (dyadic l) * V - V * spectralIndicator a (dyadic (l + 1))‖ ≤
      (2 : ℝ) ^ (l + 1) * ‖diagonal a * V - (2 : ℝ) • (V * diagonal a)‖ := by
  let b := fun i => 2 * a i
  have hb (i : Fin N) : b i = 0 ∨ b i = 2 ∨ ∃ k, b i = dyadic k := by
    change 2 * a i = 0 ∨ 2 * a i = 2 ∨ ∃ k, 2 * a i = dyadic k
    rcases Set.mem_insert_iff.mp (ha i) with h | ⟨k, h⟩
    · simp [h]
    · rw [← h]
      cases k with
      | zero => simp
      | succ k =>
        exact Or.inr (Or.inr ⟨k, by rw [dyadic_succ]; ring⟩)
  have hE : spectralIndicator b (dyadic l) = spectralIndicator a (dyadic (l + 1)) := by
    unfold spectralIndicator
    congr 1
    funext i
    have he : b i = dyadic l ↔ a i = dyadic (l + 1) := by
      change 2 * a i = dyadic l ↔ _
      rw [dyadic_succ]
      constructor <;> intro h <;> linarith
    simp only [he]
  have hV := dyadic_intertwine V a b l (fun i => dyadicSpectrum_cases (ha i)) hb
  rw [hE] at hV
  have hD : diagonal b = (2 : ℝ) • diagonal a := by
    rw [← diagonal_smul]
    rfl
  rw [hD, mul_smul_comm] at hV
  exact hV

/-- Compression of a shift between two projections preserves its source Gram
up to the shift's intertwining defect. -/
theorem source_gram_compression {P Q X Y : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hX : Contraction X) :
    ‖(P * X * Q)ᵀ * (P * Y * Q) - Q * (Xᵀ * Y) * Q‖ ≤ ‖P * Y - Y * Q‖ := by
  have he : (P * X * Q)ᵀ * (P * Y * Q) - Q * (Xᵀ * Y) * Q =
      (Q * Xᵀ) * ((P * Y - Y * Q) * Q) := by
    simp only [Matrix.transpose_mul, hP.1, hQ.1]
    calc
      _ = Q * Xᵀ * (P * P) * Y * Q - Q * (Xᵀ * Y) * Q := by noncomm_ring
      _ = (Q * Xᵀ) * ((P * Y - Y * Q) * Q) := by
        rw [hP.2, sub_mul, mul_assoc Y Q Q, hQ.2]
        noncomm_ring
  rw [he]
  exact (mul_left_le ((contraction_projection hQ).mul hX.transpose) _).trans
    (mul_right_le (contraction_projection hQ) _)

/-- Compression of a shift between two projections preserves its range Gram
up to the shift's intertwining defect. -/
theorem range_gram_compression {P Q X : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hX : Contraction X) :
    ‖(P * X * Q) * (P * X * Q)ᵀ - P * (X * Xᵀ) * P‖ ≤ ‖P * X - X * Q‖ := by
  have he : (P * X * Q) * (P * X * Q)ᵀ - P * (X * Xᵀ) * P =
      (P * (X * Q - P * X)) * (Xᵀ * P) := by
    simp only [Matrix.transpose_mul, hP.1, hQ.1]
    calc
      _ = P * X * (Q * Q) * Xᵀ * P - P * (X * Xᵀ) * P := by noncomm_ring
      _ = (P * (X * Q - P * X)) * (Xᵀ * P) := by
        rw [hQ.2, mul_sub, ← mul_assoc P P X, hP.2]
        noncomm_ring
  rw [he, norm_sub_rev (P * X) (X * Q)]
  exact (mul_right_le (hX.transpose.mul (contraction_projection hP)) _).trans
    (mul_left_le (contraction_projection hP) _)

/-- Replacing the clock by a nearby Hermitian matrix perturbs its weighted
intertwining equation by at most the scaled clock error. -/
theorem intertwine_perturbation {A B X : Mat N} (hX : Contraction X) (c : ℝ) :
    ‖B * X - c • (X * B)‖ ≤ ‖A * X - c • (X * A)‖ + (1 + |c|) * ‖B - A‖ := by
  have he : B * X - c • (X * B) = (A * X - c • (X * A)) +
      ((B - A) * X - c • (X * (B - A))) := by
    simp only [sub_mul, mul_sub, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul]
  exact add_le_add (mul_right_le hX _) (mul_le_mul_of_nonneg_left (mul_left_le hX _) (abs_nonneg _))

/-- Source Gram errors of compressed branches add only the original block error
and the intertwining error of the second branch. -/
theorem source_gram_compression_le {P Q X Y R : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hX : Contraction X) (hr : Q * R * Q = R) :
    ‖(P * X * Q)ᵀ * (P * Y * Q) - R‖ ≤ ‖P * Y - Y * Q‖ + ‖Xᵀ * Y - R‖ := by
  have he : Q * (Xᵀ * Y) * Q - R = Q * (Xᵀ * Y - R) * Q := by
    rw [mul_sub, sub_mul, hr]
  have hs : ‖Q * (Xᵀ * Y) * Q - R‖ ≤ ‖Xᵀ * Y - R‖ := by
    rw [he]
    have h := contraction_projection hQ
    exact (mul_right_le h _).trans (mul_left_le h _)
  calc
    _ ≤ ‖(P * X * Q)ᵀ * (P * Y * Q) - Q * (Xᵀ * Y) * Q‖ +
          ‖Q * (Xᵀ * Y) * Q - R‖ := by
      rw [show (P * X * Q)ᵀ * (P * Y * Q) - R =
          ((P * X * Q)ᵀ * (P * Y * Q) - Q * (Xᵀ * Y) * Q) +
            (Q * (Xᵀ * Y) * Q - R) by abel]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (source_gram_compression hP hQ hX) hs

/-- The range Gram of a row of compressed branches differs from its target
by the original row error plus the sum of branch intertwining errors. -/
theorem range_gram_compression_sum {ι : Type*} [Fintype ι] {P Q : Mat N}
    (X : ι → Mat N) (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hX : ∀ i, Contraction (X i)) :
    ‖(∑ i, (P * X i * Q) * (P * X i * Q)ᵀ) - P‖ ≤
      (∑ i, ‖P * X i - X i * Q‖) + ‖(∑ i, X i * (X i)ᵀ) - 1‖ := by
  let T := ∑ i, X i * (X i)ᵀ
  let G := fun i => (P * X i * Q) * (P * X i * Q)ᵀ - P * (X i * (X i)ᵀ) * P
  have he : (∑ i, (P * X i * Q) * (P * X i * Q)ᵀ) - P = (∑ i, G i) + P * (T - 1) * P := by
    simp only [G, T, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_sub,
      sub_mul, mul_one, hP.2]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => range_gram_compression hP hQ (hX i))
  · have h := contraction_projection hP
    exact (mul_right_le h _).trans (mul_left_le h _)

#print axioms exists_dyadic_rounding
#print axioms dyadic_shift
#print axioms source_gram_compression_le
#print axioms range_gram_compression_sum

end Networks.MatrixClock
