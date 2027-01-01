import Networks.CutUpper

/-! Gaussian information along an ordered sequence of input coordinates. -/

noncomputable section

namespace Networks.GapAugCut

open Matrix
open scoped Classical

variable {r c : Type}

/-- The covariance of a column of a real channel applied to one standard Gaussian. -/
def columnCov (v : r → ℝ) : Matrix r r ℝ :=
  replicateCol Unit v * replicateRow Unit v

@[simp] theorem columnCov_apply (v : r → ℝ) (i j : r) :
    columnCov v i j = v i * v j := by simp [columnCov, Matrix.mul_apply]

private theorem columnCov_psd (v : r → ℝ) : (columnCov v).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (replicateCol Unit v)
  convert h using 1
  ext i j
  simp [Matrix.mul_apply, columnCov]

variable [Fintype r] [DecidableEq r] [DecidableEq c]

/-- The unit-noise output covariance when exactly the listed columns remain unknown. -/
def columnNoise (v : c → r → ℝ) (s : Finset c) : Matrix r r ℝ :=
  1 + ∑ k ∈ s, columnCov (v k)

omit [Fintype r] in
private theorem columnNoise_pd (v : c → r → ℝ) (s : Finset c) :
    (columnNoise v s).PosDef := by
  apply PosDef.one.add_posSemidef
  induction s using Finset.induction_on with
  | empty => simpa using (PosSemidef.zero : (0 : Matrix r r ℝ).PosSemidef)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (columnCov_psd (v j)).add ih

/-- The ordinary Gaussian information in nats. -/
def columnRate (v : c → r → ℝ) (s : Finset c) : ℝ :=
  Real.log (columnNoise v s).det / 2

@[simp] theorem columnRate_empty (v : c → r → ℝ) : columnRate v ∅ = 0 := by
  simp [columnRate, columnNoise]

private theorem det_column (A : Matrix r r ℝ) (ha : A.PosDef) (v : r → ℝ) :
    (A + columnCov v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
  rw [columnCov, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr ha.det_pos.ne')]
  congr 1
  have hm : A⁻¹ * replicateCol Unit v = replicateCol Unit (A⁻¹ *ᵥ v) := by
    ext i j
    rfl
  rw [Matrix.mul_assoc, hm, det_unique]
  simp [replicateRow_mul_replicateCol_apply]

private theorem logdet_column (A : Matrix r r ℝ) (ha : A.PosDef) (v : r → ℝ) :
    Real.log (A + columnCov v).det / 2 =
      Real.log A.det / 2 + Real.log (1 + v ⬝ᵥ (A⁻¹ *ᵥ v)) / 2 := by
  have hq : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    simpa using ha.inv.posSemidef.dotProduct_mulVec_nonneg v
  rw [det_column A ha v, Real.log_mul ha.det_pos.ne' (by positivity)]
  ring

private theorem projection_le (A : Matrix r r ℝ) (ha : A.PosDef) (v w : r → ℝ)
    (hw : w ≠ 0) : (w ⬝ᵥ v)^2 / (w ⬝ᵥ (A *ᵥ w)) ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  let x := A⁻¹ *ᵥ v
  let q := w ⬝ᵥ (A *ᵥ w)
  let t := w ⬝ᵥ v
  have hx : A *ᵥ x = v := by
    change A *ᵥ (A⁻¹ *ᵥ v) = v
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
      one_mulVec]
  have hs : Aᵀ = A := by simpa using ha.isHermitian.eq
  have hswap : x ⬝ᵥ (A *ᵥ w) = t := by
    dsimp [t]
    rw [← dotProduct_transpose_mulVec A, hs, hx, dotProduct_comm]
  have hq : 0 < q := by simpa [q] using ha.dotProduct_mulVec_pos hw
  have h := ha.posSemidef.dotProduct_mulVec_nonneg (q • x - t • w)
  have h' : 0 ≤ (q • x - t • w) ⬝ᵥ (A *ᵥ (q • x - t • w)) := by simpa using h
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hx] at h'
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hswap] at h'
  change t ^ 2 / q ≤ v ⬝ᵥ x
  apply (div_le_iff₀ hq).mpr
  have he : x ⬝ᵥ v = v ⬝ᵥ x := dotProduct_comm _ _
  rw [he] at h'
  have hpoly : 0 ≤ q * ((v ⬝ᵥ x) * q - t ^ 2) := by
    convert h' using 1
    dsimp [q, t]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpoly hq)

omit [Fintype r] in
private theorem columnNoise_insert (v : c → r → ℝ) (s : Finset c) {j : c}
    (h : j ∉ s) : columnNoise v (insert j s) = columnNoise v s + columnCov (v j) := by
  unfold columnNoise
  rw [Finset.sum_insert h, add_left_comm, add_comm (columnCov (v j))]

private theorem quad_columnNoise (v : c → r → ℝ) (s : Finset c) (w : r → ℝ) :
    w ⬝ᵥ (columnNoise v s *ᵥ w) = w ⬝ᵥ w + ∑ j ∈ s, (w ⬝ᵥ v j)^2 := by
  have h (s : Finset c) : (∑ j ∈ s, columnCov (v j)) *ᵥ w =
      ∑ j ∈ s, (v j ⬝ᵥ w) • v j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mulVec, ih]
      congr 1
      ext i
      simp only [Matrix.mulVec, dotProduct, columnCov_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  rw [columnNoise, add_mulVec, one_mulVec, h, dotProduct_add, dotProduct_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (v j) w, sq]

/-- A single input can be decoded using any scalar projection of the output.
The determinant difference is its information when the listed inputs remain. -/
theorem columnRate_step (v : c → r → ℝ) (s : Finset c) {j : c} (hj : j ∉ s)
    (w : r → ℝ) (hw : w ≠ 0) :
    columnRate v s +
      Real.log (1 + (w ⬝ᵥ v j)^2 / (w ⬝ᵥ w + ∑ k ∈ s, (w ⬝ᵥ v k)^2)) / 2 ≤
      columnRate v (insert j s) := by
  have ha := columnNoise_pd v s
  have hq : 0 < w ⬝ᵥ (columnNoise v s *ᵥ w) := by
    simpa using ha.dotProduct_mulVec_pos hw
  unfold columnRate
  rw [columnNoise_insert v s hj, logdet_column _ ha, ← quad_columnNoise]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (projection_le _ ha _ _ hw)

/-- Adding an extra independent Gaussian input cannot lower the information. -/
theorem columnRate_step_zero (v : c → r → ℝ) (s : Finset c) {j : c} (hj : j ∉ s) :
    columnRate v s ≤ columnRate v (insert j s) := by
  unfold columnRate
  have ha := columnNoise_pd v s
  rw [columnNoise_insert v s hj, logdet_column _ ha]
  have h : 0 ≤ v j ⬝ᵥ ((columnNoise v s)⁻¹ *ᵥ v j) := by
    simpa using ha.inv.posSemidef.dotProduct_mulVec_nonneg (v j)
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith)) (by norm_num))

/-- Compare scalar achievable rates using an interference set larger than
the one actually left in a chain rule term. -/
theorem scalarInfo_mono (v : c → r → ℝ) {s t : Finset c} (hst : s ⊆ t)
    (j : c) (w : r → ℝ) (hw : w ≠ 0) :
    Real.log (1 + (w ⬝ᵥ v j)^2 / (w ⬝ᵥ w + ∑ k ∈ t, (w ⬝ᵥ v k)^2)) / 2 ≤
      Real.log (1 + (w ⬝ᵥ v j)^2 / (w ⬝ᵥ w + ∑ k ∈ s, (w ⬝ᵥ v k)^2)) / 2 := by
  have hq : 0 < w ⬝ᵥ w + ∑ k ∈ s, (w ⬝ᵥ v k)^2 := by
    rw [← quad_columnNoise]
    simpa using (columnNoise_pd v s).dotProduct_mulVec_pos hw
  have hst' : (∑ k ∈ s, (w ⬝ᵥ v k)^2) ≤ ∑ k ∈ t, (w ⬝ᵥ v k)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hst fun k _ _ => sq_nonneg _
  have hq' : 0 < w ⬝ᵥ w + ∑ k ∈ t, (w ⬝ᵥ v k)^2 :=
    hq.trans_le (add_le_add le_rfl hst')
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add le_rfl
      (div_le_div_of_nonneg_left (sq_nonneg _) hq (add_le_add le_rfl hst')))) (by norm_num)

/-- A stage of the Gaussian chain rule. Each term is bounded below using
scalar reception and the full set of possible interferers in that stage. -/
theorem sum_le_columnRate (v : c → r → ℝ) (base stage : Finset c)
    (hd : Disjoint base stage) (rate : c → ℝ)
    (h : ∀ j ∈ stage, rate j ≤ 0 ∨ ∃ w : r → ℝ, w ≠ 0 ∧
      rate j ≤ Real.log (1 + (w ⬝ᵥ v j)^2 /
        (w ⬝ᵥ w + ∑ k ∈ base ∪ stage.erase j, (w ⬝ᵥ v k)^2)) / 2) :
    columnRate v base + ∑ j ∈ stage, rate j ≤ columnRate v (base ∪ stage) := by
  induction stage using Finset.induction_on with
  | empty => simp
  | @insert j stage hj ih =>
    have hb : j ∉ base := fun hjb => Finset.disjoint_left.mp hd hjb (Finset.mem_insert_self _ _)
    have hdst : Disjoint base stage := hd.mono_right (Finset.subset_insert _ _)
    have hnext := ih hdst (fun k hk => by
      rcases h k (Finset.mem_insert_of_mem hk) with hzero | ⟨w, hw, hw'⟩
      · exact Or.inl hzero
      refine Or.inr ⟨w, hw, hw'.trans (scalarInfo_mono v ?_ k w hw)⟩
      exact Finset.union_subset_union Finset.Subset.rfl (Finset.erase_subset_erase _ (Finset.subset_insert _ _)))
    have hmem : j ∉ base ∪ stage := by simp [hb, hj]
    have he : base ∪ insert j stage = insert j (base ∪ stage) := by ext k; simp
    rw [Finset.sum_insert hj, ← add_assoc, add_right_comm, he]
    calc
      _ ≤ columnRate v (base ∪ stage) + rate j := add_le_add hnext le_rfl
      _ ≤ columnRate v (insert j (base ∪ stage)) := by
        rcases h j (Finset.mem_insert_self _ _) with hzero | ⟨w, hw, hw'⟩
        · exact (add_le_of_nonpos_right hzero).trans (columnRate_step_zero v _ hmem)
        · rw [Finset.erase_insert hj] at hw'
          exact (add_le_add le_rfl hw').trans (columnRate_step v _ hmem w hw)

omit [Fintype r] in
/-- With every column present, the sum of column covariances is the Gram matrix. -/
theorem columnNoise_univ [Fintype c] (v : c → r → ℝ) :
    columnNoise v Finset.univ = 1 + (of (fun i j => v j i) : Matrix r c ℝ) *
      (of (fun i j => v j i) : Matrix r c ℝ)ᵀ := by
  ext i j
  simp [columnNoise, Matrix.mul_apply]

/-- Extra signal columns increase the Gaussian information. -/
theorem columnRate_mono (v : c → r → ℝ) {s t : Finset c} (hst : s ⊆ t) :
    columnRate v s ≤ columnRate v t := by
  have hd : Disjoint s (t \ s) := Finset.disjoint_sdiff
  have h := sum_le_columnRate v s (t \ s) hd (fun _ => 0) (fun _ _ => Or.inl le_rfl)
  simpa [Finset.union_sdiff_of_subset hst] using h

/-- Rename any selected input coordinates. -/
theorem columnRate_map {a : Type} (v : c → r → ℝ) (f : a ↪ c) (s : Finset a) :
    columnRate (v ∘ f) s = columnRate v (s.map f) := by
  simp [columnRate, columnNoise]

@[simp] theorem dot_unit (v : r → ℝ) (i : r) : (Pi.single i (1 : ℝ)) ⬝ᵥ v = v i := by
  simp [single_dotProduct]

theorem unit_ne_zero (i : r) : (Pi.single i (1 : ℝ) : r → ℝ) ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp at h'

/-- A single output alone sees the sum of the powers at its input. -/
theorem rowRate_le (v : c → r → ℝ) (s : Finset c) (row : r) :
    Real.log (1 + ∑ j ∈ s, (v j row)^2) / 2 ≤ columnRate v s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hstep := columnRate_step v s hj (Pi.single row (1 : ℝ)) (unit_ne_zero row)
    simp only [dot_unit, Pi.single_eq_same] at hstep
    have hS : 0 ≤ ∑ k ∈ s, (v k row)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hpos : 0 < 1 + ∑ k ∈ s, (v k row)^2 := by linarith
    rw [Finset.sum_insert hj]
    calc
      _ = Real.log (1 + ∑ k ∈ s, (v k row)^2) / 2 +
          Real.log (1 + (v j row)^2 / (1 + ∑ k ∈ s, (v k row)^2)) / 2 := by
        rw [← add_div, ← Real.log_mul hpos.ne' (by positivity)]
        congr 2
        field_simp
        ring
      _ ≤ columnRate v (insert j s) := (add_le_add ih le_rfl).trans hstep

/-- A bank cut keeps one column that broadcasts to `rows`, and `base` many
columns that sum at `row`. It uses disjoint observations for the two terms. -/
theorem bankRate_le (v : c → r → ℝ) (base : Finset c) (extra : c) (row : r)
    (rows : Finset r) (hextra : extra ∉ base)
    (hbase : ∀ j ∈ base, v j row = 1)
    (hrows : ∀ i ∈ rows, v extra i = 1)
    (hzero : ∀ j ∈ base, ∀ i ∈ rows, v j i = 0) :
    Real.log (1 + (base.card : ℝ)) / 2 + Real.log (1 + (rows.card : ℝ)) / 2 ≤
      columnRate v (insert extra base) := by
  have hrow := rowRate_le v base row
  have hsum : ∑ j ∈ base, (v j row)^2 = (base.card : ℝ) := by
    trans ∑ j ∈ base, (1 : ℝ)
    · exact Finset.sum_congr rfl fun j hj => by simp [hbase j hj]
    · simp
  rw [hsum] at hrow
  by_cases hempty : rows = ∅
  · simpa [hempty] using hrow.trans (columnRate_step_zero v base hextra)
  let w : r → ℝ := fun i => if i ∈ rows then 1 else 0
  have hw : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    intro he
    have hi' := congrFun he i
    simp [w, hi] at hi'
  have eval (z : r → ℝ) : w ⬝ᵥ z = ∑ i ∈ rows, z i := by
    simp [w, dotProduct, ite_mul]
  have heval : w ⬝ᵥ w = (rows.card : ℝ) := by
    rw [eval]
    trans ∑ i ∈ rows, (1 : ℝ)
    · exact Finset.sum_congr rfl fun i hi => by simp [w, hi]
    · simp
  have hv : w ⬝ᵥ v extra = (rows.card : ℝ) := by
    rw [eval]
    trans ∑ i ∈ rows, (1 : ℝ)
    · exact Finset.sum_congr rfl hrows
    · simp
  have hz : ∑ j ∈ base, (w ⬝ᵥ v j)^2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [eval, Finset.sum_eq_zero (hzero j hj), zero_pow (by decide : 2 ≠ 0)]
  have hcard : (rows.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hstep := columnRate_step v base hextra w hw
  rw [heval, hv, hz, add_zero, pow_two, mul_div_cancel_right₀ _ hcard] at hstep
  exact (add_le_add hrow le_rfl).trans hstep

end Networks.GapAugCut
