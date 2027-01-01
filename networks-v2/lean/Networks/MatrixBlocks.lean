import Networks.Gram
import Capacity.Edges
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NoncommRing

/-! Orthogonal matrix blocks and the Frobenius estimate from distinguishing bits. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Networks.MatrixBlocks

/-- Mutually orthogonal projection blocks on one side of a rectangular map.
The sum may be a proper corner of the ambient identity. -/
structure Partition (ι n : Type*) [Fintype n] where
  proj : ι → Matrix n n ℝ
  isProjection : ∀ i, Capacity.Edge.IsProjection (proj i)
  orthogonal : ∀ i j, i ≠ j → proj i * proj j = 0

variable {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]

namespace Partition

variable (P : Partition ι n)

/-- The projection on a union of blocks. -/
def select (s : Finset ι) : Matrix n n ℝ := ∑ i ∈ s, P.proj i

/-- The identity on the space covered by the partition. -/
def unit : Matrix n n ℝ := P.select Finset.univ

omit [Fintype ι] in
theorem proj_transpose (i : ι) : (P.proj i)ᵀ = P.proj i := (P.isProjection i).1

omit [Fintype ι] in
theorem proj_adjoint (i : ι) : (P.proj i)ᴴ = P.proj i := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using P.proj_transpose i

omit [Fintype ι] in
theorem proj_idem (i : ι) : P.proj i * P.proj i = P.proj i := (P.isProjection i).2

variable [DecidableEq ι]

omit [Fintype ι] in
theorem proj_mul_select (i : ι) (s : Finset ι) :
    P.proj i * P.select s = if i ∈ s then P.proj i else 0 := by
  rw [select, Matrix.mul_sum]
  calc
    _ = ∑ j ∈ s, if i = j then P.proj i else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst j
        simp [P.proj_idem]
      · rw [ite_eq_right h, P.orthogonal i j h]
    _ = _ := by simp

omit [Fintype ι] [DecidableEq ι] in
theorem select_transpose (s : Finset ι) : (P.select s)ᵀ = P.select s := by
  simp only [select, transpose_sum, P.proj_transpose]

omit [Fintype ι] in
theorem select_mul_proj (s : Finset ι) (i : ι) :
    P.select s * P.proj i = if i ∈ s then P.proj i else 0 := by
  by_cases h : i ∈ s <;>
    simpa only [transpose_mul, P.select_transpose, P.proj_transpose, h, ite_true, ite_false,
      transpose_zero] using congrArg Matrix.transpose (P.proj_mul_select i s)

omit [Fintype ι] in
theorem select_isProjection (s : Finset ι) : Capacity.Edge.IsProjection (P.select s) := by
  refine ⟨P.select_transpose s, ?_⟩
  conv_lhs => rw [select, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by
    change P.proj i * P.select s = P.proj i
    rw [P.proj_mul_select, ite_eq_left hi]

@[simp] theorem unit_mul_proj (i : ι) : P.unit * P.proj i = P.proj i := by
  rw [unit, P.select_mul_proj, ite_eq_left (Finset.mem_univ _)]

@[simp] theorem proj_mul_unit (i : ι) : P.proj i * P.unit = P.proj i := by
  rw [unit, P.proj_mul_select, ite_eq_left (Finset.mem_univ _)]

@[simp] theorem unit_mul_select (s : Finset ι) : P.unit * P.select s = P.select s := by
  change P.unit * (∑ i ∈ s, P.proj i) = _
  simp only [Matrix.mul_sum, P.unit_mul_proj, select]

@[simp] theorem select_mul_unit (s : Finset ι) : P.select s * P.unit = P.select s := by
  change (∑ i ∈ s, P.proj i) * P.unit = _
  simp only [Matrix.sum_mul, P.proj_mul_unit, select]

theorem unit_isProjection : Capacity.Edge.IsProjection P.unit :=
  P.select_isProjection Finset.univ

end Partition

/-- The block from source label `j` to receiving label `i`. -/
def block (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) (i j : ι) :
    Matrix m n ℝ := P.proj i * Y * Q.proj j

/-- Keep exactly the blocks whose two labels match. -/
def pinch (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    Matrix m n ℝ := ∑ i, block P Q Y i i

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem pinch_mul_proj (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) (j : ι) :
    pinch P Q Y * Q.proj j = block P Q Y j j := by
  rw [pinch, Matrix.sum_mul, Finset.sum_eq_single j]
  · simp only [block, Matrix.mul_assoc, Q.proj_idem]
  · intro i _ hij
    simp only [block, Matrix.mul_assoc, Q.orthogonal i j hij, Matrix.mul_zero]
  · simp

omit [DecidableEq ι] in
theorem proj_mul_pinch (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) (i : ι) :
    P.proj i * pinch P Q Y = block P Q Y i i := by
  rw [pinch, Matrix.mul_sum, Finset.sum_eq_single i]
  · simp only [block, ← Matrix.mul_assoc, P.proj_idem]
  · intro j _ hji
    simp only [block, ← Matrix.mul_assoc, P.orthogonal i j hji.symm, Matrix.zero_mul]
  · simp

theorem unit_mul_pinch (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    P.unit * pinch P Q Y = pinch P Q Y := by
  simp only [pinch, Matrix.mul_sum, block, ← Matrix.mul_assoc, P.unit_mul_proj]

theorem pinch_mul_unit (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    pinch P Q Y * Q.unit = pinch P Q Y := by
  simp only [pinch, Matrix.sum_mul, block, Matrix.mul_assoc, Q.proj_mul_unit]

@[simp] theorem block_pinch (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (i j : ι) : block P Q (pinch P Q Y) i j = if i = j then block P Q Y i j else 0 := by
  change (P.proj i * pinch P Q Y) * Q.proj j = _
  rw [proj_mul_pinch]
  by_cases hij : i = j
  · subst j
    simp only [block, ite_true, Matrix.mul_assoc, Q.proj_idem]
  · simp only [block, ite_eq_right hij, Matrix.mul_assoc, Q.orthogonal i j hij, Matrix.mul_zero]

omit [DecidableEq ι] in
theorem pinch_adjoint (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    (pinch P Q Y)ᴴ = pinch Q P Yᴴ := by
  simp only [pinch, block, conjTranspose_sum, conjTranspose_mul, P.proj_adjoint, Q.proj_adjoint,
    Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem block_sub (P : Partition ι m) (Q : Partition ι n) (Y Z : Matrix m n ℝ) (i j : ι) :
    block P Q (Y - Z) i j = block P Q Y i j - block P Q Z i j := by
  simp only [block, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq ι] in
theorem pinch_eq_self_of_supported (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (h : ∀ i, P.proj i * Y = Y * Q.proj i) (hY : Y * Q.unit = Y) : pinch P Q Y = Y := by
  have he (i : ι) : block P Q Y i i = Y * Q.proj i := by
    simp only [block, h, Matrix.mul_assoc, Q.proj_idem]
  simp only [pinch, he, ← Matrix.mul_sum]
  exact hY

omit [DecidableEq ι] in
/-- Pythagoras for the left block rows of a supported matrix. -/
theorem norm_sq_left (P : Partition ι m) (Y : Matrix m n ℝ) (hY : P.unit * Y = Y) :
    ‖Y‖ ^ 2 = ∑ i, ‖P.proj i * Y‖ ^ 2 := by
  have h (i : ι) : (((P.proj i * Y)ᴴ) * (P.proj i * Y)).trace =
      (Yᴴ * (P.proj i * Y)).trace := by
    rw [conjTranspose_mul, P.proj_adjoint, Matrix.mul_assoc Yᴴ,
      ← Matrix.mul_assoc (P.proj i), P.proj_idem]
  simp only [Gram.frobenius_sq_eq_trace, h]
  calc
    _ = (Yᴴ * (P.unit * Y)).trace := by rw [hY]
    _ = _ := by simp only [Partition.unit, Partition.select, Matrix.sum_mul, Matrix.mul_sum,
      trace_sum]

/-- Pythagoras for the right block columns of a supported matrix. -/
theorem norm_sq_right (Q : Partition ι n) (Y : Matrix m n ℝ) (hY : Y * Q.unit = Y) :
    ‖Y‖ ^ 2 = ∑ i, ‖Y * Q.proj i‖ ^ 2 := by
  have hQ : Q.unitᴴ = Q.unit := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Q.unit_isProjection.1
  have hs : Q.unit * Yᴴ = Yᴴ := by
    simpa only [conjTranspose_mul, hQ] using congrArg Matrix.conjTranspose hY
  have he (i : ι) : ‖Q.proj i * Yᴴ‖ = ‖Y * Q.proj i‖ := by
    rw [← frobenius_norm_conjTranspose (Y * Q.proj i), conjTranspose_mul, Q.proj_adjoint]
  simpa only [frobenius_norm_conjTranspose, he] using norm_sq_left Q Yᴴ hs

/-- The squares of all rectangular blocks add to the square of a supported map. -/
theorem norm_sq_blocks (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (hl : P.unit * Y = Y) (hr : Y * Q.unit = Y) :
    ‖Y‖ ^ 2 = ∑ i, ∑ j, ‖block P Q Y i j‖ ^ 2 := by
  rw [norm_sq_left P Y hl]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact norm_sq_right Q (P.proj i * Y) (by rw [Matrix.mul_assoc, hr])

/-- The norm square of a sum of row-supported matrices is the sum of the squares. -/
theorem sum_supported_norm_sq (P : Partition ι m) (R : ι → Matrix m n ℝ)
    (hR : ∀ i, P.proj i * R i = R i) : ‖∑ i, R i‖ ^ 2 = ∑ i, ‖R i‖ ^ 2 := by
  have hunit (i : ι) : P.unit * R i = R i := by
    calc
      _ = P.unit * (P.proj i * R i) := by rw [hR]
      _ = R i := by rw [← Matrix.mul_assoc, P.unit_mul_proj, hR]
  have hs : P.unit * (∑ i, R i) = ∑ i, R i := by simp only [Matrix.mul_sum, hunit]
  rw [norm_sq_left P _ hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcut : P.proj j * (∑ i, R i) = R j := by
    rw [Matrix.mul_sum, Finset.sum_eq_single j]
    · exact hR j
    · intro i _ hij
      calc
        _ = P.proj j * (P.proj i * R i) := by rw [hR]
        _ = 0 := by rw [← Matrix.mul_assoc, P.orthogonal j i hij.symm, Matrix.zero_mul]
    · simp
  rw [hcut]

/-- Only the off-diagonal blocks remain after removing the matching blocks. -/
theorem offdiag_sq_eq_sum (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (hl : P.unit * Y = Y) (hr : Y * Q.unit = Y) :
    ‖Y - pinch P Q Y‖ ^ 2 = ∑ i, ∑ j, if i = j then 0 else ‖block P Q Y i j‖ ^ 2 := by
  have hl' : P.unit * (Y - pinch P Q Y) = Y - pinch P Q Y := by
    rw [Matrix.mul_sub, hl, unit_mul_pinch]
  have hr' : (Y - pinch P Q Y) * Q.unit = Y - pinch P Q Y := by
    rw [Matrix.sub_mul, hr, pinch_mul_unit]
  rw [norm_sq_blocks P Q _ hl' hr']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [block_sub, block_pinch]
  by_cases h : i = j <;> simp [h]

/-- Equivalently, accumulate all blocks that leave each matched right column. -/
theorem offdiag_sq_eq_sum_right (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (hl : P.unit * Y = Y) (hr : Y * Q.unit = Y) :
    ‖Y - pinch P Q Y‖ ^ 2 = ∑ i, ‖(P.unit - P.proj i) * Y * Q.proj i‖ ^ 2 := by
  have hr' : (Y - pinch P Q Y) * Q.unit = Y - pinch P Q Y := by
    rw [Matrix.sub_mul, hr, pinch_mul_unit]
  rw [norm_sq_right Q _ hr']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_mul, pinch_mul_proj, Matrix.sub_mul, hl, Matrix.sub_mul, block]

section RectangularCompression

variable [DecidableEq m] [DecidableEq n]

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
/-- Left compression by an orthogonal projection decreases Frobenius norm. -/
theorem projection_mul_left_le (P : Matrix m m ℝ) (Y : Matrix m n ℝ)
    (hP : Capacity.Edge.IsProjection P) : ‖P * Y‖ ≤ ‖Y‖ := by
  have hstar : Pᴴ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.1
  have hcc : (1 - P)ᴴ * (1 - P) = (1 : Matrix m m ℝ) - P := by
    simp only [conjTranspose_sub, conjTranspose_one, hstar, Matrix.sub_mul, Matrix.mul_sub,
      hP.2, Matrix.one_mul, Matrix.mul_one, sub_self, sub_zero]
  have h := (posSemidef_conjTranspose_mul_self (1 - P)).conjTranspose_mul_mul_same Y
  have hh := h.trace_nonneg
  rw [hcc] at hh
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_one, Matrix.mul_assoc] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Gram.frobenius_sq_eq_trace, Gram.frobenius_sq_eq_trace, conjTranspose_mul, hstar,
    Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc P P Y, hP.2]
  exact sub_nonneg.mp hh

omit [Fintype ι] [DecidableEq ι] [DecidableEq m] in
/-- Right compression by an orthogonal projection decreases Frobenius norm. -/
theorem projection_mul_right_le (Q : Matrix n n ℝ) (Y : Matrix m n ℝ)
    (hQ : Capacity.Edge.IsProjection Q) : ‖Y * Q‖ ≤ ‖Y‖ := by
  have hstar : Qᴴ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.1
  rw [← frobenius_norm_conjTranspose (Y * Q), conjTranspose_mul, hstar,
    ← frobenius_norm_conjTranspose Y]
  exact projection_mul_left_le Q Yᴴ hQ

/-- All the listed blocks account for at most the ambient squared norm. -/
theorem sum_norm_sq_blocks_le (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    ∑ i, ∑ j, ‖block P Q Y i j‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
  let Z := P.unit * Y * Q.unit
  have hl : P.unit * Z = Z := by simp only [Z, ← Matrix.mul_assoc, P.unit_isProjection.2]
  have hr : Z * Q.unit = Z := by simp only [Z, Matrix.mul_assoc, Q.unit_isProjection.2]
  have hb (i j : ι) : block P Q Z i j = block P Q Y i j := by
    calc
      _ = (P.proj i * P.unit) * Y * (Q.unit * Q.proj j) := by
        simp only [block, Z, Matrix.mul_assoc]
      _ = _ := by simp only [block, P.proj_mul_unit, Q.unit_mul_proj]
  have hnorm : ‖Z‖ ≤ ‖Y‖ := (projection_mul_right_le Q.unit _ Q.unit_isProjection).trans
    (projection_mul_left_le P.unit Y P.unit_isProjection)
  have he := norm_sq_blocks P Q Z hl hr
  simp only [hb] at he
  rw [← he]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm

end RectangularCompression

/-- Real scalar associated with a bit on a joint eigenspace. -/
def bitScalar (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_difference_norm_sq (a b : Bool) (Y : Matrix m n ℝ) :
    ‖(bitScalar a - bitScalar b) • Y‖ ^ 2 = if a = b then 0 else ‖Y‖ ^ 2 := by
  cases a <;> cases b <;> simp [bitScalar, norm_neg, neg_smul]

omit [Fintype ι] [DecidableEq ι] in
private theorem block_intertwine (P : Partition ι m) (Q : Partition ι n)
    (Y : Matrix m n ℝ) (L : Matrix m m ℝ) (R : Matrix n n ℝ) (b : ι → Bool)
    (hl : ∀ i, P.proj i * L = bitScalar (b i) • P.proj i)
    (hr : ∀ j, R * Q.proj j = bitScalar (b j) • Q.proj j) (i j : ι) :
    block P Q (L * Y - Y * R) i j = (bitScalar (b i) - bitScalar (b j)) • block P Q Y i j := by
  calc
    _ = (P.proj i * L) * Y * Q.proj j - P.proj i * Y * (R * Q.proj j) := by
      simp only [block, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hl, hr]; simp only [block, Matrix.smul_mul, Matrix.mul_smul, sub_smul,
      Matrix.mul_assoc]

variable {κ : Type*} [Fintype κ]

/-- Equation `body-blocks`. Each unmatched block is charged to a bit that
distinguishes its labels. The bits may be any finite family of exact binary
eigenspace labels, with the same labels on both sides. -/
theorem offdiag_sq_le_intertwine [DecidableEq m] [DecidableEq n]
    (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (hYl : P.unit * Y = Y) (hYr : Y * Q.unit = Y)
    (L : κ → Matrix m m ℝ) (R : κ → Matrix n n ℝ) (b : κ → ι → Bool)
    (hl : ∀ k i, P.proj i * L k = bitScalar (b k i) • P.proj i)
    (hr : ∀ k j, R k * Q.proj j = bitScalar (b k j) • Q.proj j)
    (hsep : ∀ i j, i ≠ j → ∃ k, b k i ≠ b k j) :
    ‖Y - pinch P Q Y‖ ^ 2 ≤ ∑ k, ‖L k * Y - Y * R k‖ ^ 2 := by
  have hentry (i j : ι) :
      (if i = j then 0 else ‖block P Q Y i j‖ ^ 2) ≤
        ∑ k, ‖block P Q (L k * Y - Y * R k) i j‖ ^ 2 := by
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [ite_eq_right hij]
      obtain ⟨k, hk⟩ := hsep i j hij
      calc
        _ = ‖block P Q (L k * Y - Y * R k) i j‖ ^ 2 := by
          rw [block_intertwine P Q Y _ _ (b k) (hl k) (hr k),
            bit_difference_norm_sq, ite_eq_right hk]
        _ ≤ _ := Finset.single_le_sum (f := fun t => ‖block P Q (L t * Y - Y * R t) i j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [offdiag_sq_eq_sum P Q Y hYl hYr]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ‖block P Q (L k * Y - Y * R k) i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = ∑ i, ∑ k, ∑ j, ‖block P Q (L k * Y - Y * R k) i j‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ‖block P Q (L k * Y - Y * R k) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun k _ => sum_norm_sq_blocks_le P Q _

/-- Select the blocks with a prescribed bit set to one. -/
def Partition.bit (P : Partition ι n) (b : ι → Bool) : Matrix n n ℝ :=
  P.select (Finset.univ.filter fun i => b i = true)

theorem Partition.proj_mul_bit (P : Partition ι n) (b : ι → Bool) (i : ι) :
    P.proj i * P.bit b = bitScalar (b i) • P.proj i := by
  rw [Partition.bit, P.proj_mul_select]
  cases hi : b i <;> simp [hi, bitScalar]

theorem Partition.bit_mul_proj (P : Partition ι n) (b : ι → Bool) (i : ι) :
    P.bit b * P.proj i = bitScalar (b i) • P.proj i := by
  rw [Partition.bit, P.select_mul_proj]
  cases hi : b i <;> simp [hi, bitScalar]

/-- The defect of a union of labels on a supported map is controlled by the
whole off-diagonal part. -/
theorem selectIntertwine_sq_le (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ)
    (hl : P.unit * Y = Y) (hr : Y * Q.unit = Y) (s : Finset ι) :
    ‖P.select s * Y - Y * Q.select s‖ ^ 2 ≤ ‖Y - pinch P Q Y‖ ^ 2 := by
  let Z := P.select s * Y - Y * Q.select s
  let b (i : ι) := decide (i ∈ s)
  have hZl : P.unit * Z = Z := by
    unfold Z
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, P.unit_mul_select, ← Matrix.mul_assoc, hl]
  have hZr : Z * Q.unit = Z := by
    unfold Z
    rw [Matrix.sub_mul, Matrix.mul_assoc, hr, Matrix.mul_assoc, Q.select_mul_unit]
  have hs₁ (i : ι) : P.proj i * P.select s = bitScalar (b i) • P.proj i := by
    by_cases hi : i ∈ s <;> simp [P.proj_mul_select, bitScalar, b, hi]
  have hs₂ (i : ι) : Q.select s * Q.proj i = bitScalar (b i) • Q.proj i := by
    by_cases hi : i ∈ s <;> simp [Q.select_mul_proj, bitScalar, b, hi]
  change ‖Z‖ ^ 2 ≤ _
  rw [norm_sq_blocks P Q Z hZl hZr, offdiag_sq_eq_sum P Q Y hl hr]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [show block P Q Z i j = (bitScalar (b i) - bitScalar (b j)) • block P Q Y i j from
    block_intertwine P Q Y _ _ b hs₁ hs₂ i j, bit_difference_norm_sq]
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij]
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl

omit [DecidableEq ι] in
/-- The source Gram matrix of the pinched map is the sum of the individual
matching blocks' source Gram matrices. -/
theorem pinch_gram_source (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    (pinch P Q Y)ᴴ * pinch P Q Y = ∑ i, (block P Q Y i i)ᴴ * block P Q Y i i := by
  have he (i : ι) : (pinch P Q Y)ᴴ * block P Q Y i i =
      (block P Q Y i i)ᴴ * block P Q Y i i := by
    have hproj : P.proj i * block P Q Y i i = block P Q Y i i := by
      simp only [block, ← Matrix.mul_assoc, P.proj_idem]
    calc
      _ = (pinch P Q Y)ᴴ * (P.proj i * block P Q Y i i) := by rw [hproj]
      _ = (P.proj i * pinch P Q Y)ᴴ * block P Q Y i i := by
        simp only [conjTranspose_mul, P.proj_adjoint, Matrix.mul_assoc]
      _ = _ := by rw [proj_mul_pinch]
  calc
    _ = ∑ i, (pinch P Q Y)ᴴ * block P Q Y i i := Matrix.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun i _ => he i

omit [DecidableEq ι] in
/-- The analogous identity for the receiving Gram matrix. -/
theorem pinch_gram_range (P : Partition ι m) (Q : Partition ι n) (Y : Matrix m n ℝ) :
    pinch P Q Y * (pinch P Q Y)ᴴ = ∑ i, block P Q Y i i * (block P Q Y i i)ᴴ := by
  have h := pinch_gram_source Q P Yᴴ
  have hb (i : ι) : block Q P Yᴴ i i = (block P Q Y i i)ᴴ := by
    simp only [block, conjTranspose_mul, P.proj_adjoint, Q.proj_adjoint, Matrix.mul_assoc]
  simpa only [hb, ← pinch_adjoint, conjTranspose_conjTranspose] using h

section JointPartition

variable [DecidableEq n]

private def bitFactor (B : Matrix n n ℝ) (b : Bool) : Matrix n n ℝ :=
  if b then B else 1 - B

private theorem bitFactor_projection {B : Matrix n n ℝ} (hB : Capacity.Edge.IsProjection B)
    (b : Bool) : Capacity.Edge.IsProjection (bitFactor B b) := by
  cases b
  · change Capacity.Edge.IsProjection (1 - B)
    refine ⟨by simp only [transpose_sub, transpose_one, hB.1], ?_⟩
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hB.2, sub_self, sub_zero]
  · exact hB

private theorem commute_bitFactor {A B : Matrix n n ℝ} (h : Commute A B) (b : Bool) :
    Commute A (bitFactor B b) := by
  cases b
  · exact (Commute.one_right A).sub_right h
  · exact h

private theorem mul_bitFactor {B : Matrix n n ℝ} (hB : Capacity.Edge.IsProjection B)
    (b : Bool) : B * bitFactor B b = bitScalar b • bitFactor B b := by
  cases b <;> simp [bitFactor, bitScalar, mul_sub, hB.2]

/-- The product of each bit projection or its complement, as specified by `u`. -/
def jointProj : {k : ℕ} → (Fin k → Matrix n n ℝ) → (Fin k → Bool) → Matrix n n ℝ
  | 0, _, _ => 1
  | _ + 1, B, u => bitFactor (B 0) (u 0) * jointProj (fun j => B j.succ) (Fin.tail u)

/-- A matrix commuting with every bit also commutes with the joint blocks. -/
theorem commute_jointProj {k : ℕ} {B : Fin k → Matrix n n ℝ} {D : Matrix n n ℝ}
    (h : ∀ i, Commute D (B i)) (u : Fin k → Bool) : Commute D (jointProj B u) := by
  induction k with
  | zero => exact Commute.one_right D
  | succ k ih =>
    exact (commute_bitFactor (h 0) (u 0)).mul_right (ih (fun j => h j.succ) (Fin.tail u))

private theorem jointProj_projection {k : ℕ} {B : Fin k → Matrix n n ℝ}
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u : Fin k → Bool) : Capacity.Edge.IsProjection (jointProj B u) := by
  induction k with
  | zero => exact ⟨transpose_one, one_mul 1⟩
  | succ k ih =>
    let A := bitFactor (B 0) (u 0)
    let T := jointProj (fun j => B j.succ) (Fin.tail u)
    have hA := bitFactor_projection (hB 0) (u 0)
    have hT := ih (fun i => hB i.succ) (fun i j => hcomm i.succ j.succ) (Fin.tail u)
    have hc : Commute A T := commute_jointProj (fun i =>
      (commute_bitFactor (show Commute (B i.succ) (B 0) from hcomm i.succ 0) (u 0)).symm) _
    change Capacity.Edge.IsProjection (A * T)
    refine ⟨by rw [transpose_mul, hA.1, hT.1, hc.eq], ?_⟩
    rw [hc.symm.mul_mul_mul_comm A T, hA.2, hT.2]

private theorem mul_jointProj {k : ℕ} {B : Fin k → Matrix n n ℝ}
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u : Fin k → Bool) (i : Fin k) : B i * jointProj B u = bitScalar (u i) • jointProj B u := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [jointProj, ← Matrix.mul_assoc, mul_bitFactor (hB 0), Matrix.smul_mul]
    · have hswap : Commute (B j.succ) (bitFactor (B 0) (u 0)) :=
        commute_bitFactor (hcomm j.succ 0) (u 0)
      have ht := ih (fun i => hB i.succ) (fun i j => hcomm i.succ j.succ) (Fin.tail u) j
      change B j.succ * (bitFactor (B 0) (u 0) * jointProj (fun i => B i.succ) (Fin.tail u)) = _
      rw [← Matrix.mul_assoc, hswap.eq, Matrix.mul_assoc, ht, Matrix.mul_smul]
      rfl

private theorem jointProj_mul {k : ℕ} {B : Fin k → Matrix n n ℝ}
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u : Fin k → Bool) (i : Fin k) : jointProj B u * B i = bitScalar (u i) • jointProj B u := by
  simpa only [transpose_mul, (hB i).1, (jointProj_projection hB hcomm u).1, transpose_smul] using
    congrArg Matrix.transpose (mul_jointProj hB hcomm u i)

private theorem jointProj_orthogonal {k : ℕ} {B : Fin k → Matrix n n ℝ}
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u v : Fin k → Bool) (hne : u ≠ v) : jointProj B u * jointProj B v = 0 := by
  have h : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := h
  have he : bitScalar (u i) • (jointProj B u * jointProj B v) =
      bitScalar (v i) • (jointProj B u * jointProj B v) := by
    rw [← Matrix.smul_mul, ← jointProj_mul hB hcomm u i, Matrix.mul_assoc,
      mul_jointProj hB hcomm v i, Matrix.mul_smul]
  cases hu : u i <;> cases hv : v i <;> simp_all [bitScalar]

private theorem sum_bits_cons {A : Type*} [AddCommMonoid A] {k : ℕ}
    (F : (Fin (k + 1) → Bool) → A) :
    (∑ u, F u) = (∑ u : Fin k → Bool, F (Fin.cons true u)) + ∑ u : Fin k → Bool, F (Fin.cons false u) := by
  calc
    _ = ∑ p : Bool × (Fin k → Bool), F (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool]

private theorem sum_jointProj {k : ℕ} (B : Fin k → Matrix n n ℝ) :
    ∑ u : Fin k → Bool, jointProj B u = 1 := by
  induction k with
  | zero =>
    let _ : Unique (Fin 0 → Bool) := ⟨⟨fun _ => false⟩, fun _ => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [sum_bits_cons]
    simp only [jointProj, Fin.cons_zero, Fin.tail_cons, ← Matrix.mul_sum, ih, Matrix.mul_one,
      bitFactor, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel]

/-- The joint partition of commuting projection bits, including zero blocks. -/
def joint {k : ℕ} (B : Fin k → Matrix n n ℝ) (hB : ∀ i, Capacity.Edge.IsProjection (B i))
    (hcomm : ∀ i j, B i * B j = B j * B i) : Partition (Fin k → Bool) n where
  proj := jointProj B
  isProjection := jointProj_projection hB hcomm
  orthogonal := jointProj_orthogonal hB hcomm

@[simp] theorem joint_unit {k : ℕ} (B : Fin k → Matrix n n ℝ)
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i) :
    (joint B hB hcomm).unit = 1 := sum_jointProj B

theorem mul_joint_proj {k : ℕ} (B : Fin k → Matrix n n ℝ)
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u : Fin k → Bool) (i : Fin k) :
    B i * (joint B hB hcomm).proj u = bitScalar (u i) • (joint B hB hcomm).proj u :=
  mul_jointProj hB hcomm u i

theorem joint_proj_mul {k : ℕ} (B : Fin k → Matrix n n ℝ)
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    (u : Fin k → Bool) (i : Fin k) :
    (joint B hB hcomm).proj u * B i = bitScalar (u i) • (joint B hB hcomm).proj u :=
  jointProj_mul hB hcomm u i

theorem joint_proj_commute {k : ℕ} (B : Fin k → Matrix n n ℝ)
    (hB : ∀ i, Capacity.Edge.IsProjection (B i)) (hcomm : ∀ i j, B i * B j = B j * B i)
    {D : Matrix n n ℝ} (hD : ∀ i, Commute D (B i)) (u : Fin k → Bool) :
    Commute D ((joint B hB hcomm).proj u) := commute_jointProj hD u

end JointPartition
end Networks.MatrixBlocks

#print axioms Networks.MatrixBlocks.offdiag_sq_le_intertwine
#print axioms Networks.MatrixBlocks.selectIntertwine_sq_le
#print axioms Networks.MatrixBlocks.pinch_gram_source
#print axioms Networks.MatrixBlocks.pinch_gram_range
#print axioms Networks.MatrixBlocks.joint
#print axioms Networks.MatrixBlocks.joint_unit
#print axioms Networks.MatrixBlocks.joint_proj_commute
