import Networks.MatrixClockSpectral
import Networks.MatrixPayLevel
import Networks.MatrixReadBits

/-! Ambient dyadic clock levels and simultaneous two-branch Gram and rank bounds. -/

noncomputable section

namespace Networks.MatrixClock

open Matrix
open scoped Matrix

variable {N : ℕ}

abbrev Row (N : ℕ) := Matrix (Fin N) (Fin N ⊕ Fin N) ℝ

section OperatorNorm

open scoped Matrix.Norms.L2Operator

def rowOpNorm (M : Row N) : ℝ := ‖M‖

private theorem clockBranch_contracts (Q : Mat N) (W : unitary (Mat N))
    (hQ : Capacity.Edge.IsProjection Q) : Contraction (clockBranch Q W) := by
  have hW : Contraction (W : Mat N) := by
    change ‖(W : Mat N)‖ ≤ 1
    rw [← mul_one (W : Mat N), CStarRing.norm_coe_unitary_mul]
    exact contraction_one
  exact hW.mul (contraction_complement hQ)

/-- A row of two contractions has Euclidean operator norm at most √2. -/
theorem rowOpNorm_fromCols_le {X Y : Mat N} (hX : Contraction X) (hY : Contraction Y) :
    rowOpNorm (fromCols X Y) ≤ Real.sqrt 2 := by
  let M := fromCols X Y
  change ‖M‖ ≤ Real.sqrt 2
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)]
  have he : ‖M * Mᴴ‖ = ‖M‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self Mᴴ
  have hgram : M * Mᴴ = X * Xᴴ + Y * Yᴴ := by
    rw [show M = fromCols X Y from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows]
  rw [← he, hgram]
  have hXX : Contraction (X * Xᴴ) := hX.mul (by rw [conjTranspose_eq_transpose_of_trivial]; exact hX.transpose)
  have hYY : Contraction (Y * Yᴴ) := hY.mul (by rw [conjTranspose_eq_transpose_of_trivial]; exact hY.transpose)
  exact (norm_add_le _ _).trans (by have h := add_le_add hXX hYY; norm_num at h; exact h)

end OperatorNorm

open scoped Matrix.Norms.Frobenius

def clockRow (Q : Mat N) (W₀ W₁ : unitary (Mat N)) : Row N :=
  fromCols (clockBranch Q W₀) (clockBranch Q W₁)

def compressedClockRow {A Q V : Mat N} (L : SpectralLevels A Q V)
    (V₀ V₁ : Mat N) (l : ℕ) : Row N :=
  fromCols (L.E l * V₀ * L.E (l + 1)) (L.E l * V₁ * L.E (l + 1))

def levelGramBudget (δ : ℝ) (l : ℕ) : ℝ := (1 + (2 : ℝ) ^ (l + 4)) * δ

/-- The diagonal clock formulas yield both Gram estimates in the ambient space,
using a common bound on the two original branch rows and two original Gram rows. -/
theorem exists_clock_two_branch_levels (Q A₀ : Mat N) (W₀ W₁ : unitary (Mat N))
    (hQ : Capacity.Edge.IsProjection Q) (hA₀ : A₀.IsHermitian) (hA₀c : Contraction A₀)
    {δ : ℝ}
    (h₀ : let A := clockMatrix Q A₀; let V := clockBranch Q W₀
      ‖A * V - (2 : ℝ) • (V * A)‖ ≤ δ)
    (h₁ : let A := clockMatrix Q A₀; let V := clockBranch Q W₁
      ‖A * V - (2 : ℝ) • (V * A)‖ ≤ δ)
    (hsource : let V := clockRow Q W₀ W₁
      ‖Vᴴ * V - fromBlocks (1 - Q) 0 0 (1 - Q)‖ ≤ δ)
    (hrange : let V := clockRow Q W₀ W₁; ‖V * Vᴴ - 1‖ ≤ δ) :
    ∃ L : SpectralLevels (clockMatrix Q A₀) Q (clockBranch Q W₀),
      ‖clockMatrix Q A₀ - L.B‖ ≤ δ ∧ |2 * (L.E 0).trace - (N : ℝ)| ≤ 4 * δ ^ 2 ∧
      ∀ l, let P := L.E l; let P' := L.E (l + 1)
        let M := compressedClockRow L (clockBranch Q W₀) (clockBranch Q W₁) l
        let e := levelGramBudget δ l
        rowOpNorm M ≤ Real.sqrt 2 ∧
          ‖Mᴴ * M - fromBlocks P' 0 0 P'‖ ≤ e ∧ ‖M * Mᴴ - P‖ ≤ e ∧
          |2 * P'.trace - P.trace| ≤ 4 * e ^ 2 := by
  obtain ⟨L⟩ := exists_clock_spectral_levels Q A₀ W₀ hQ hA₀ hA₀c
  let S := (1 : Mat N) - Q
  let A := clockMatrix Q A₀
  let V₀ := clockBranch Q W₀
  let V₁ := clockBranch Q W₁
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₀
  have hV₀ : Contraction V₀ := clockBranch_contracts Q W₀ hQ
  have hV₁ : Contraction V₁ := clockBranch_contracts Q W₁ hQ
  have hround : ‖A - L.B‖ ≤ δ := L.round_error.trans h₀
  refine ⟨L, hround, ?_, ?_⟩
  · rw [L.root]
    exact MatrixPay.clocks_root_level_rank (clockRow Q W₀ W₁) Q hQ hδ hsource hrange
  · intro l
    let P := L.E l
    let P' := L.E (l + 1)
    let M := compressedClockRow L V₀ V₁ l
    let a := (2 : ℝ) ^ (l + 1) * (4 * δ)
    let e := levelGramBudget δ l
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hSQ : S * P' = P' := by
      have h := L.orthogonal 0 (l + 1) (by omega)
      rw [L.root] at h
      change (1 - Q) * P' = P'
      rw [sub_mul, one_mul, h, sub_zero]
    have hshift (X : Mat N) (hX : Contraction X) (hx : ‖A * X - (2 : ℝ) • (X * A)‖ ≤ δ) :
        ‖P * X - X * P'‖ ≤ a :=
      (L.shift X hX l).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h := MatrixPay.compressed_level_gram P P' S V₀ V₁
      (L.projection l) (L.projection (l + 1)) hSQ hV₀ hV₁ ha
      (hshift V₀ hV₀ h₀) (hshift V₁ hV₁ h₁)
    have he : δ + 2 * a = e := by
      dsimp [a, e, levelGramBudget]
      rw [show l + 4 = (l + 1) + 3 by omega, pow_add]
      ring
    have hs : ‖Mᴴ * M - fromBlocks P' 0 0 P'‖ ≤ e :=
      h.1.trans ((add_le_add_left hsource _).trans_eq he)
    have ht : ‖M * Mᴴ - P‖ ≤ e := h.2.trans ((add_le_add_left hrange _).trans_eq he)
    have he₀ := (norm_nonneg _).trans hs
    refine ⟨rowOpNorm_fromCols_le (((contraction_projection (L.projection l)).mul hV₀).mul
        (contraction_projection (L.projection (l + 1))))
      (((contraction_projection (L.projection l)).mul hV₁).mul
        (contraction_projection (L.projection (l + 1)))), hs, ht, ?_⟩
    rw [abs_sub_comm]
    exact MatrixPay.clocks_root_rank M P' P (L.projection (l + 1)) (L.projection l) he₀ hs ht

/-- The two corner compressions of a letter intertwine a compressed branch up
 to the original commutator and the letter leakage on the two levels. -/
theorem compressed_branch_letter_intertwine {P Q V : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hV : Contraction V) (X : Mat N) :
    ‖(P * X * P) * (P * V * Q) - (P * V * Q) * (Q * X * Q)‖ ≤
      ‖X * V - V * X‖ + ‖P * X - X * P‖ + ‖Q * X - X * Q‖ := by
  have htop : (P * X * P) * (P * V * Q) = P * X * P * V * Q := by
    rw [show (P * X * P) * (P * V * Q) = (P * X) * (P * P) * V * Q by noncomm_ring, hP.2]
  have hbot : (P * V * Q) * (Q * X * Q) = P * V * Q * X * Q := by
    rw [show (P * V * Q) * (Q * X * Q) = (P * V) * (Q * Q) * X * Q by noncomm_ring, hQ.2]
  have he : (P * X * P) * (P * V * Q) - (P * V * Q) * (Q * X * Q) =
      P * (X * V - V * X) * Q - P * X * (1 - P) * V * Q + (P * V) * ((1 - Q) * X * Q) := by
    rw [htop, hbot]
    noncomm_ring
  have hcP := contraction_projection hP
  have hcQ := contraction_projection hQ
  have hbase : ‖P * (X * V - V * X) * Q‖ ≤ ‖X * V - V * X‖ :=
    (mul_right_le hcQ _).trans (mul_left_le hcP _)
  have hleft : ‖P * X * (1 - P) * V * Q‖ ≤ ‖P * X - X * P‖ :=
    (mul_right_le hcQ _).trans ((mul_right_le hV _).trans (projection_letter_leakage hP X).2)
  have hright : ‖(P * V) * ((1 - Q) * X * Q)‖ ≤ ‖Q * X - X * Q‖ :=
    (mul_left_le (hcP.mul hV) _).trans (projection_letter_leakage hQ X).1
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hbase hleft)) hright)

private theorem frobenius_norm_fromCols_le (X Y : Mat N) :
    ‖fromCols X Y‖ ≤ ‖X‖ + ‖Y‖ := by
  have hsq : ‖fromCols X Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
    rw [Gram.frobenius_sq_eq_trace, Matrix.trace_mul_comm (fromCols X Y)ᴴ,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, trace_add,
      Matrix.trace_mul_comm X, Matrix.trace_mul_comm Y,
      ← Gram.frobenius_sq_eq_trace, ← Gram.frobenius_sq_eq_trace]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [hsq]
  nlinarith only [mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

private theorem fromCols_subtract (A B C D : Mat N) :
    fromCols A B - fromCols C D = fromCols (A - C) (B - D) := by
  ext i j
  cases j <;> rfl

/-- The two compressed branches jointly transport a compressed letter, with a
bound using only the two original branch commutators and its clock commutator. -/
theorem SpectralLevels.row_letter_intertwine {A Q V : Mat N} (L : SpectralLevels A Q V)
    (V₀ V₁ X : Mat N) (hV₀ : Contraction V₀) (hV₁ : Contraction V₁) (hX : Contraction X) (l : ℕ) :
    let P := L.E l; let P' := L.E (l + 1)
    let M := compressedClockRow L V₀ V₁ l
    let X' := P' * X * P'
    ‖(P * X * P) * M - M * fromBlocks X' 0 0 X'‖ ≤
      ‖X * V₀ - V₀ * X‖ + ‖X * V₁ - V₁ * X‖ +
        2 * ((2 : ℝ) ^ (l + 1) + 2 ^ (l + 2)) * (‖A * X - X * A‖ + 2 * ‖A - L.B‖) := by
  let P := L.E l
  let P' := L.E (l + 1)
  let M := compressedClockRow L V₀ V₁ l
  let X' := P' * X * P'
  let H := ‖A * X - X * A‖ + 2 * ‖A - L.B‖
  let D := fun V => (P * X * P) * (P * V * P') - (P * V * P') * X'
  have he : (P * X * P) * M - M * fromBlocks X' 0 0 X' = fromCols (D V₀) (D V₁) := by
    dsimp only [M, compressedClockRow, D]
    change (P * X * P) * fromCols (P * V₀ * P') (P * V₁ * P') - _ = _
    rw [mul_fromCols, fromCols_mul_fromBlocks, mul_zero, mul_zero, add_zero, zero_add, fromCols_subtract]
  change ‖(P * X * P) * M - M * fromBlocks X' 0 0 X'‖ ≤ _
  rw [he]
  have hbranch (V : Mat N) (hV : Contraction V) :
      ‖D V‖ ≤ ‖X * V - V * X‖ + (2 : ℝ) ^ (l + 1) * H + (2 : ℝ) ^ (l + 2) * H :=
    (compressed_branch_letter_intertwine (L.projection l) (L.projection (l + 1)) hV X).trans
      (add_le_add (add_le_add le_rfl (L.letter X hX l)) (L.letter X hX (l + 1)))
  calc
    _ ≤ ‖D V₀‖ + ‖D V₁‖ := frobenius_norm_fromCols_le _ _
    _ ≤ _ := add_le_add (hbranch V₀ hV₀) (hbranch V₁ hV₁)
    _ = _ := by change _ = _ + 2 * (_ + _) * H; ring

/-- Transport the bit formula across the row of two compressed shifts. The
budget for each letter includes the branch commutator and the two corner
commutators. The bit uses two signs and the powers of a shift and its transpose. -/
theorem compressed_clock_bit_intertwine {P Q V₀ V₁ : Mat N}
    (hP : Capacity.Edge.IsProjection P) (hQ : Capacity.Edge.IsProjection Q)
    (hV₀ : Contraction V₀) (hV₁ : Contraction V₁)
    (B C U : Mat N) (hB : Contraction B) (hC : Contraction C) (hU : Contraction U)
    {e : ℝ} (h : ∀ X ∈ [B, C, U, Uᵀ], ∀ V ∈ [V₀, V₁],
      ‖X * V - V * X‖ + ‖P * X - X * P‖ + ‖Q * X - X * Q‖ ≤ e) (l : ℕ) :
    let X₀ := MatrixReadBits.bit P (P * B * P) (P * C * P) (P * U * P) l
    let X₁ := MatrixReadBits.bit Q (Q * B * Q) (Q * C * Q) (Q * U * Q) l
    let M := fromCols (P * V₀ * Q) (P * V₁ * Q)
    ‖X₀ * M - M * fromBlocks X₁ 0 0 X₁‖ ≤ (4 * (l : ℝ) + 4) * e := by
  let X₀ := MatrixReadBits.bit P (P * B * P) (P * C * P) (P * U * P) l
  let X₁ := MatrixReadBits.bit Q (Q * B * Q) (Q * C * Q) (Q * U * Q) l
  let D := fun V => X₀ * (P * V * Q) - (P * V * Q) * X₁
  have hcompress {R X : Mat N} (hR : Capacity.Edge.IsProjection R) (hX : Contraction X) :
      Contraction (R * X * R) :=
    ((contraction_projection hR).mul hX).mul (contraction_projection hR)
  have hbranch (V : Mat N) (hV : Contraction V) (hVm : V ∈ [V₀, V₁]) :
      ‖D V‖ ≤ (2 * (l : ℝ) + 2) * e := by
    have hcorner : P * (P * V * Q) = (P * V * Q) * Q := by
      rw [← mul_assoc P (P * V) Q, ← mul_assoc P P V, hP.2, mul_assoc (P * V) Q Q, hQ.2]
    have hletter (X : Mat N) (hXm : X ∈ [B, C, U, Uᵀ]) :
        ‖(P * X * P) * (P * V * Q) - (P * V * Q) * (Q * X * Q)‖ ≤ e :=
      (compressed_branch_letter_intertwine hP hQ hV X).trans (h X hXm V hVm)
    have htr : ‖(P * U * P)ᵀ * (P * V * Q) - (P * V * Q) * (Q * U * Q)ᵀ‖ ≤ e := by
      simp only [Matrix.transpose_mul, hP.1, hQ.1, mul_assoc]
      simpa only [mul_assoc] using hletter Uᵀ (by simp)
    exact MatrixReadBits.bit_intertwine hcorner (hcompress hP hB) (hcompress hQ hB)
      (hcompress hP hC) (hcompress hQ hC) (hcompress hP hU) (hcompress hQ hU)
      (hletter B (by simp)) (hletter C (by simp)) (hletter U (by simp)) htr l
  change ‖X₀ * fromCols (P * V₀ * Q) (P * V₁ * Q) -
    fromCols (P * V₀ * Q) (P * V₁ * Q) * fromBlocks X₁ 0 0 X₁‖ ≤ _
  rw [mul_fromCols, fromCols_mul_fromBlocks, mul_zero, mul_zero, add_zero, zero_add, fromCols_subtract]
  calc
    _ = ‖fromCols (D V₀) (D V₁)‖ := rfl
    _ ≤ ‖D V₀‖ + ‖D V₁‖ := frobenius_norm_fromCols_le _ _
    _ ≤ _ := add_le_add (hbranch V₀ hV₀ (by simp)) (hbranch V₁ hV₁ (by simp))
    _ = _ := by ring

#print axioms exists_clock_two_branch_levels
#print axioms SpectralLevels.row_letter_intertwine
#print axioms compressed_clock_bit_intertwine

end Networks.MatrixClock
