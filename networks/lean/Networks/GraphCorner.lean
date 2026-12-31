import Networks.Expansion
import Networks.Window
import Capacity.RoundBlocks
import Networks.GraphInput

/-! Exact coordinates and spectral rounding inside a projection's range. -/

noncomputable section

namespace Networks.GraphCorner

open Matrix Capacity Capacity.Edge
open scoped Classical

variable {n r : ℕ}

private theorem scalar_round {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    let p : ℝ := if x < 1 / 2 then 0 else 1
    (p - x) ^ 2 ≤ x - x * x ∧ |p - x| ≤ 2 * (x - x * x) := by
  dsimp only
  split_ifs with h
  · rw [zero_sub, neg_sq, abs_neg, abs_of_nonneg hx]
    have hp : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx (by linarith)
    constructor <;> nlinarith [hp]
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    have hp : 0 ≤ (1 - x) * (2 * x - 1) :=
      mul_nonneg (sub_nonneg.mpr h1) (by linarith)
    constructor <;> nlinarith [hp]

/-- Spectral rounding uses the actual coordinate space. Both errors vanish
on eigenvalues zero and one. No enlargement of the matrix algebra occurs. -/
theorem round_contraction_trace (X : Matrix (Fin r) (Fin r) ℝ)
    (hX : X.PosSemidef) (hcX : (1 - X).PosSemidef) :
    ∃ F : Matrix (Fin r) (Fin r) ℝ, IsProjection F ∧
      ((F - X)ᵀ * (F - X)).trace ≤ (X - X * X).trace ∧
      |F.trace - X.trace| ≤ 2 * (X - X * X).trace := by
  let U := hX.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ) (star U)
  let x := hX.isHermitian.eigenvalues
  have heX : e X = diagonal x := hX.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have htrace (M : Matrix (Fin r) (Fin r) ℝ) : (e M).trace = M.trace := by
    unfold e
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
  have htranspose (M : Matrix (Fin r) (Fin r) ℝ) : e Mᵀ = (e M)ᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (map_star e M)
  have hec : (e (1 - X)).PosSemidef := by
    simpa only [e, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hcX.conjTranspose_mul_mul_same (U : Matrix (Fin r) (Fin r) ℝ)
  rw [map_sub, map_one, heX, ← diagonal_one, diagonal_sub] at hec
  have hx (i : Fin r) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨hX.eigenvalues_nonneg i, sub_nonneg.mp ((posSemidef_diagonal_iff.mp hec) i)⟩
  let p (i : Fin r) : ℝ := if x i < 1 / 2 then 0 else 1
  let F := e.symm (diagonal p)
  have heF : e F = diagonal p := e.apply_symm_apply _
  have hF : IsProjection F := by
    constructor
    · apply e.injective
      change e Fᵀ = e F
      rw [htranspose, heF, diagonal_transpose]
    · apply e.injective
      change e (F * F) = e F
      rw [map_mul, heF, diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : x i < 1 / 2 <;> simp [p, hi]
  have hsq : ((F - X)ᵀ * (F - X)).trace = ∑ i, (p i - x i) ^ 2 := by
    rw [← htrace ((F - X)ᵀ * (F - X))]
    simp only [map_mul, htranspose, map_sub, heF, heX,
      diagonal_sub, diagonal_transpose, diagonal_mul_diagonal, trace_diagonal, pow_two]
  have hdefect : (X - X * X).trace = ∑ i, (x i - x i * x i) := by
    rw [← htrace (X - X * X)]
    simp only [map_sub, map_mul, heX, diagonal_mul_diagonal,
      diagonal_sub, trace_diagonal]
  have hdiff : F.trace - X.trace = ∑ i, (p i - x i) := by
    rw [← htrace F, ← htrace X, heF, heX, trace_diagonal, trace_diagonal,
      Finset.sum_sub_distrib]
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hsq, hdefect]
    exact Finset.sum_le_sum fun i _ => (scalar_round (hx i).1 (hx i).2).1
  · rw [hdiff, hdefect, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (scalar_round (hx i).1 (hx i).2).2)

/-- The same spectral estimates, with normalized traces. -/
theorem round_contraction (X : Matrix (Fin r) (Fin r) ℝ)
    (hX : X.PosSemidef) (hcX : (1 - X).PosSemidef) :
    ∃ F : Matrix (Fin r) (Fin r) ℝ, IsProjection F ∧
      sqNorm (F - X) ≤ tau (X - X * X) ∧
      |tau F - tau X| ≤ 2 * tau (X - X * X) := by
  obtain ⟨F, hF, hs, ht⟩ := round_contraction_trace X hX hcX
  refine ⟨F, hF, div_le_div_of_nonneg_right hs (Nat.cast_nonneg _), ?_⟩
  unfold tau
  have habs : |(Fintype.card (Fin r) : ℝ)| = (Fintype.card (Fin r) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div, abs_div, habs, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

/-- An orthonormal rectangular matrix identifies the full smaller matrix
algebra with the corner cut out by `A`. -/
structure Coordinates (A : Matrix (Fin n) (Fin n) ℝ) where
  dim : ℕ
  basis : Matrix (Fin n) (Fin dim) ℝ
  isometry : basisᵀ * basis = 1
  range : basis * basisᵀ = A

theorem coordinates (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsProjection A) :
    Nonempty (Coordinates A) := by
  obtain ⟨r, W, hW, hWW⟩ := Window.projection_factor hA
  exact ⟨⟨r, W, by simpa only [conjTranspose_eq_transpose_of_trivial] using hW,
    by simpa only [conjTranspose_eq_transpose_of_trivial] using hWW⟩⟩

namespace Coordinates

variable {A : Matrix (Fin n) (Fin n) ℝ} (c : Coordinates A)

def extend (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  c.basis * F * c.basisᵀ

def compress (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin c.dim) (Fin c.dim) ℝ :=
  c.basisᵀ * X * c.basis

theorem extend_mul (F G : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend (F * G) = c.extend F * c.extend G := by
  dsimp [extend]
  symm
  calc
    _ = c.basis * F * (c.basisᵀ * c.basis) * G * c.basisᵀ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [c.isometry]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem extend_transpose (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend Fᵀ = (c.extend F)ᵀ := by
  simp only [extend, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem extend_one : c.extend 1 = A := by simp [extend, c.range]

theorem extend_sub (F G : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend (F - G) = c.extend F - c.extend G := by
  simp only [extend, Matrix.mul_sub, Matrix.sub_mul]

theorem extend_zero : c.extend 0 = 0 := by simp [extend]

theorem extend_add (F G : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend (F + G) = c.extend F + c.extend G := by
  simp only [extend, Matrix.mul_add, Matrix.add_mul]

theorem extend_sum {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend (∑ i ∈ s, F i) = ∑ i ∈ s, c.extend (F i) := by
  simp only [extend, Matrix.mul_sum, Matrix.sum_mul]

theorem support_left (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    A * c.extend F = c.extend F := by
  calc
    _ = c.extend 1 * c.extend F := congrArg (fun M => M * c.extend F) c.extend_one.symm
    _ = _ := by rw [← c.extend_mul, Matrix.one_mul]

theorem support_right (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    c.extend F * A = c.extend F := by
  calc
    _ = c.extend F * c.extend 1 := congrArg (fun M => c.extend F * M) c.extend_one.symm
    _ = _ := by rw [← c.extend_mul, Matrix.mul_one]

theorem extend_projection {F : Matrix (Fin c.dim) (Fin c.dim) ℝ}
    (hF : IsProjection F) : IsProjection (c.extend F) := by
  constructor
  · rw [← c.extend_transpose, hF.1]
  · rw [← c.extend_mul, hF.2]

theorem extend_compress (X : Matrix (Fin n) (Fin n) ℝ) :
    c.extend (c.compress X) = A * X * A := by
  dsimp [extend, compress]
  calc
    _ = (c.basis * c.basisᵀ) * X * (c.basis * c.basisᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [c.range]

theorem trace_extend (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    (c.extend F).trace = F.trace := by
  rw [extend, trace_mul_comm, ← Matrix.mul_assoc, c.isometry, Matrix.one_mul]

theorem trace_range : A.trace = (c.dim : ℝ) := by
  calc
    _ = (c.extend 1).trace := congrArg Matrix.trace c.extend_one.symm
    _ = _ := by rw [c.trace_extend, trace_one, Fintype.card_fin]

theorem dim_pos (h : 0 < tau A) : 0 < c.dim := by
  have ht : 0 < A.trace := (div_pos_iff.mp h).elim (fun h => h.1)
    (fun h => False.elim (not_lt_of_ge (Nat.cast_nonneg _) h.2))
  rw [c.trace_range] at ht
  exact_mod_cast ht

theorem tau_extend (hn : 0 < n) (hr : 0 < c.dim)
    (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    tau (c.extend F) = tau A * tau F := by
  simp only [tau, Fintype.card_fin, c.trace_extend, c.trace_range]
  have hdim : (c.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
  field_simp

theorem sqNorm_extend (hn : 0 < n) (hr : 0 < c.dim)
    (F : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
    sqNorm (c.extend F) = tau A * sqNorm F := by
  rw [sqNorm, ← c.extend_transpose, ← c.extend_mul, c.tau_extend hn hr, sqNorm]

theorem compress_one : c.compress 1 = 1 := by
  simp only [compress, Matrix.mul_one, c.isometry]

theorem compress_sub (X Y : Matrix (Fin n) (Fin n) ℝ) :
    c.compress (X - Y) = c.compress X - c.compress Y := by
  simp only [compress, Matrix.mul_sub, Matrix.sub_mul]

theorem compress_posSemidef {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) : (c.compress X).PosSemidef := by
  simpa only [compress, conjTranspose_eq_transpose_of_trivial] using
    hX.conjTranspose_mul_mul_same c.basis

end Coordinates

private theorem projection_psd {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsProjection P) : P.PosSemidef := by
  have hH : Pᴴ = P := by simpa using hP.1
  simpa only [hH, hP.2] using Matrix.posSemidef_conjTranspose_mul_self P

theorem sqNorm_sub_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    sqNorm (M - N) ≤ 2 * sqNorm M + 2 * sqNorm N := by
  have h := Expansion.Projection.sqNorm_nonneg (M + N)
  simp only [sqNorm, transpose_sub, transpose_add, sub_mul, mul_sub, add_mul, mul_add,
    tau, trace_add, trace_sub, add_div, sub_div] at h ⊢
  linarith only [h]

theorem sqNorm_transpose (M : Matrix (Fin n) (Fin n) ℝ) :
    sqNorm Mᵀ = sqNorm M := by
  unfold sqNorm tau
  rw [transpose_transpose, trace_mul_comm]

/-- The spectral defect of a compression is exactly the squared leakage
through the orthogonal complement of the corner. -/
theorem compression_defect {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsProjection A) (hP : IsProjection P) :
    tau (A * P * A - (A * P * A) * (A * P * A)) =
      sqNorm ((1 - A) * P * A) := by
  have hcomp : (1 - A) * (1 - A) = 1 - A :=
    (complement_projection A hA).2
  have hprod : A * P * P * A = A * P * A := by
    rw [Matrix.mul_assoc A P P, hP.2]
  have hred : (A * P * A) * (A * P * A) = A * P * A * P * A := by
    calc
      _ = A * P * (A * A) * P * A := by noncomm_ring
      _ = _ := by rw [hA.2]
  rw [sqNorm, transpose_mul, transpose_mul, transpose_sub, transpose_one,
    hA.1, hP.1]
  have he : (A * P * (1 - A)) * ((1 - A) * P * A) =
      A * P * A - (A * P * A) * (A * P * A) := by
    calc
      _ = A * P * ((1 - A) * (1 - A)) * P * A := by noncomm_ring
      _ = A * P * P * A - A * P * A * P * A := by rw [hcomp]; noncomm_ring
      _ = _ := by rw [hprod, hred]
  simpa only [Matrix.mul_assoc] using congrArg tau he.symm

/-- Compression and rounding produce projections in the smaller algebra,
with ambient error and trace estimates in the original normalization. -/
theorem round_in_corner {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsProjection A) (hP : IsProjection P) (c : Coordinates A) :
    ∃ F : Matrix (Fin c.dim) (Fin c.dim) ℝ, IsProjection F ∧
      sqNorm (c.extend F - A * P * A) ≤ sqNorm ((1 - A) * P * A) ∧
      |tau (c.extend F) - tau (A * P * A)| ≤
        2 * sqNorm ((1 - A) * P * A) := by
  let X := c.compress P
  have hX : X.PosSemidef := c.compress_posSemidef (projection_psd hP)
  have hcX : (1 - X).PosSemidef := by
    have h := c.compress_posSemidef
      (projection_psd (complement_projection P hP))
    simpa only [c.compress_sub, c.compress_one] using h
  obtain ⟨F, hF, hs', ht'⟩ := round_contraction_trace X hX hcX
  have htrace (Y : Matrix (Fin c.dim) (Fin c.dim) ℝ) :
      (c.extend Y).trace = Y.trace := c.trace_extend Y
  have hd : tau (c.extend (X - X * X)) = sqNorm ((1 - A) * P * A) := by
    rw [c.extend_sub, c.extend_mul, show c.extend X = A * P * A from
      c.extend_compress P, compression_defect hA hP]
  refine ⟨F, hF, ?_, ?_⟩
  · rw [← c.extend_compress P, ← c.extend_sub, sqNorm,
      ← c.extend_transpose, ← c.extend_mul, ← hd]
    simp only [tau, htrace]
    exact div_le_div_of_nonneg_right hs' (Nat.cast_nonneg _)
  · rw [← c.extend_compress P, ← hd]
    simp only [tau, htrace]
    have habs : |(Fintype.card (Fin n) : ℝ)| = (Fintype.card (Fin n) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [← sub_div, abs_div, habs, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht' (Nat.cast_nonneg _)

/-- The rounded corner projection is close to both one-sided products.
These are squared normalized Hilbert--Schmidt estimates. -/
theorem round_in_corner_sides {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsProjection A) (hP : IsProjection P) (c : Coordinates A) :
    ∃ F : Matrix (Fin c.dim) (Fin c.dim) ℝ, IsProjection F ∧
      sqNorm (c.extend F - A * P) ≤ 4 * sqNorm ((1 - A) * P * A) ∧
      sqNorm (c.extend F - P * A) ≤ 4 * sqNorm ((1 - A) * P * A) ∧
      |tau (c.extend F) - tau (A * P * A)| ≤
        2 * sqNorm ((1 - A) * P * A) := by
  obtain ⟨F, hF, hs, ht⟩ := round_in_corner hA hP c
  have hl : sqNorm (A * P - A * P * A) = sqNorm ((1 - A) * P * A) := by
    have he : (A * P - A * P * A)ᵀ = (1 - A) * P * A := by
      simp only [transpose_sub, transpose_mul, hA.1, hP.1]
      noncomm_ring
    rw [← sqNorm_transpose (A * P - A * P * A), he]
  have hr : sqNorm (P * A - A * P * A) = sqNorm ((1 - A) * P * A) := by
    congr 1
    noncomm_ring
  refine ⟨F, hF, ?_, ?_, ht⟩
  · have h := sqNorm_sub_le (c.extend F - A * P * A) (A * P - A * P * A)
    have he : (c.extend F - A * P * A) - (A * P - A * P * A) =
        c.extend F - A * P := by abel
    rw [he, hl] at h
    linarith
  · have h := sqNorm_sub_le (c.extend F - A * P * A) (P * A - A * P * A)
    have he : (c.extend F - A * P * A) - (P * A - A * P * A) =
        c.extend F - P * A := by abel
    rw [he, hr] at h
    linarith

/-- Soundness is applied in the smaller matrix algebra. Its constant term
therefore scales by the trace of the corner, rather than by ambient one. -/
theorem sound_in_corner {Q V : Type*} [Fintype Q] [Fintype V]
    (S : Graph.QuestionTest Q V) {u C : ℝ} (sound : S.Sound u C)
    {A : Matrix (Fin n) (Fin n) ℝ} (c : Coordinates A)
    (hn : 0 < n) (hA : 0 < tau A)
    (F : V → Expansion.Projection.Assignment (Fin c.dim)) :
    tau (c.extend (F S.answer).val) ≤ u * tau A + C *
      ((∑ q : Q, sqNorm ((∑ i ∈ S.occurrences q, c.extend (F i).val) - A)) +
        ∑ e ∈ S.forbidden, tau (c.extend (F e.1).val * c.extend (F e.2).val)) := by
  have hr : 0 < c.dim := c.dim_pos hA
  have hsum (q : Q) :
      sqNorm ((∑ i ∈ S.occurrences q, c.extend (F i).val) - A) =
        tau A * sqNorm ((∑ i ∈ S.occurrences q, (F i).val) - 1) := by
    calc
      _ = sqNorm (c.extend ((∑ i ∈ S.occurrences q, (F i).val) - 1)) := by
        rw [c.extend_sub, c.extend_sum, c.extend_one]
      _ = _ := c.sqNorm_extend hn hr _
  have hprod (e : V × V) :
      tau (c.extend (F e.1).val * c.extend (F e.2).val) =
        tau A * tau ((F e.1).val * (F e.2).val) := by
    rw [← c.extend_mul, c.tau_extend hn hr]
  have hd :
      ((∑ q : Q, sqNorm ((∑ i ∈ S.occurrences q, c.extend (F i).val) - A)) +
        ∑ e ∈ S.forbidden, tau (c.extend (F e.1).val * c.extend (F e.2).val)) =
          tau A * S.defect F := by
    simp only [hsum, hprod, Graph.QuestionTest.defect, Expansion.Projection.overlap,
      mul_add, Finset.mul_sum]
  calc
    _ = tau A * Expansion.Projection.rank (F S.answer) := c.tau_extend hn hr _
    _ ≤ tau A * (u + C * S.defect F) :=
      mul_le_mul_of_nonneg_left (sound c.dim hr F) hA.le
    _ = _ := by rw [hd]; ring

end Networks.GraphCorner
