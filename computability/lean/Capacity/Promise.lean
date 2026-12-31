import Capacity.Perturb
import Mathlib.Tactic.FinCases

/-! The finite alphabet and the analytic and sparsity promises for the
rational channel in equation (links). -/

noncomputable section

namespace Capacity.Promise

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Fixed scale of the diagonal level matrix. -/
def xi (l : ℕ) : ℚ := 1 / (100 * (l : ℚ))

private def level {l : ℕ} (a : Fin l) : ℚ := (a.val : ℚ) + 1

private def second {l : ℕ} (s : ℚ) (a : Fin l) : ℚ :=
  s ^ 6 * (1 + xi l * level a)

/-- The second link's diagonal depends only on the dimension. -/
def fixed {l : ℕ} (s : ℚ) (levels : ∀ d : ℕ, Fin d → Fin l) (d : ℕ) (i : Fin d) : ℚ :=
  second s (levels d i)

/-- The scalar in the third link. -/
def cross (s : ℚ) : ℚ := 1 - 3 * s ^ 12 / 4

private def last (l : ℕ) (s z b r : ℚ) : ℚ :=
  z - (s ^ 12 / 2) * (xi l ^ 2 * (s * b + s ^ 2 * r))

private def rawAlphabet (l : ℕ) (s : ℚ) (bVals rVals : Finset ℚ) : Finset ℚ :=
  {0, 1, cross s} ∪ (Finset.univ.image (second (l := l) s)) ∪
    (({0, 1} : Finset ℚ) ×ˢ (bVals ×ˢ rVals)).image (fun x => last l s x.1 x.2.1 x.2.2)

/-- A finite alphabet for all constructed channels at the same scale. -/
def alphabet (l : ℕ) (s : ℚ) (bVals rVals : Finset ℚ) : Finset ℚ :=
  (rawAlphabet l s bVals rVals).filter (0 ≤ ·)

/-- The entrywise hypotheses inherited from the block construction. -/
structure Construction {l : ℕ} (levels : ∀ d : ℕ, Fin d → Fin l)
    (bVals rVals : Finset ℚ) (w : ℕ) (g : Data l) : Prop where
  a_eq : g.A = diagonal (fun i => ((levels (l * g.m) i).val : ℚ) + 1)
  b_symm : g.Bᵀ = g.B
  b_offdiag : ∀ i j, i ≠ j → g.B i j ≤ 0
  b_sparse : ∀ i, (Finset.univ.filter fun j => g.B i j ≠ 0).card ≤ w
  r_offdiag : ∀ i j, i ≠ j → g.R i j = 0
  b_entries : ∀ i j, g.B i j ∈ bVals
  r_entries : ∀ i j, g.R i j ∈ rVals

/-- The real perturbation matrix before multiplication by the last link's scale. -/
def realF {l : ℕ} (g : Data l) (s : ℚ) : Sq (l * g.m) :=
  (xi l ^ 2 • (s • g.B + s ^ 2 • g.R)).map ((↑) : ℚ → ℝ)

private theorem norm_diagonal_le {d : ℕ} (v : Fin d → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hv : ∀ i, ‖v i‖ ≤ a) : ‖diagonal v‖ ≤ a := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ha]
  exact hv

private theorem posDef_one_sub_smul {d : ℕ} (F : Sq d) (hF : Fᵀ = F) (hn : ‖F‖ ≤ 1)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) : (1 - a • F).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one,
      transpose_smul, hF]
  · intro x hx
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (F *ᵥ x)
    have hu : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))
    have hv : ‖v‖ ≤ ‖u‖ := (F.l2_opNorm_mulVec u).trans
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg u)).trans_eq (one_mul _))
    have hi : star x ⬝ᵥ (F *ᵥ x) ≤ ‖u‖ ^ 2 := by
      calc
        _ = ⟪u, v⟫ := by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
        _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hv (norm_nonneg u)
        _ = _ := (pow_two _).symm
    have hself : star x ⬝ᵥ x = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hself, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hi ha
    nlinarith only [hmul, mul_pos (sub_pos.mpr ha') (sq_pos_of_pos hu)]

private def LinkProperties {d : ℕ} (a : Finset ℚ) (w : ℕ)
    (M : Matrix (Fin d) (Fin d) ℚ) : Prop :=
  (M.map ((↑) : ℚ → ℝ)).PosDef ∧ ‖M.map ((↑) : ℚ → ℝ)‖ ≤ 2 ∧
  (∀ i, (Finset.univ.filter fun j => M i j ≠ 0).card ≤ w) ∧
  ∀ i j, M i j ∈ a

private theorem diagonal_properties {d w : ℕ} {a : Finset ℚ} (v : Fin d → ℚ)
    (h0 : ∀ i, 0 < v i) (h2 : ∀ i, v i ≤ 2) (ha : ∀ i, v i ∈ a)
    (hz : 0 ∈ a) : LinkProperties a (w + 1) (diagonal v) := by
  have he : (diagonal v).map ((↑) : ℚ → ℝ) = diagonal (fun i => (v i : ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, posDef_diagonal_iff]
    intro i
    exact_mod_cast h0 i
  · rw [he]
    apply norm_diagonal_le _ (by norm_num)
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast (h0 i).le)]
    exact_mod_cast h2 i
  · intro i
    calc
      _ ≤ ({i} : Finset (Fin d)).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra hj'
        have hne : i ≠ j := by simpa [eq_comm] using hj'
        exact (Finset.mem_filter.mp hj).2 (diagonal_apply_ne _ hne)
      _ ≤ w + 1 := by simp
  · intro i j
    by_cases h : i = j
    · subst j
      simpa using ha i
    · simpa [diagonal_apply_ne _ h] using hz

private theorem support_bound {d w : ℕ} (M B : Matrix (Fin d) (Fin d) ℚ)
    (hzero : ∀ i j, i ≠ j → B i j = 0 → M i j = 0)
    (hw : ∀ i, (Finset.univ.filter fun j => B i j ≠ 0).card ≤ w) :
    ∀ i, (Finset.univ.filter fun j => M i j ≠ 0).card ≤ w + 1 := by
  intro i
  have hsub :
      (Finset.univ.filter fun j => M i j ≠ 0) ⊆ insert i (Finset.univ.filter fun j : Fin d => B i j ≠ 0) := by
    intro j hj
    by_cases hij : i = j
    · subst j
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hb
      exact (Finset.mem_filter.mp hj).2 (hzero i j hij hb)
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (hw i) _))

/-- Every constructed channel has the promised fixed diagonal links, bounded
row support, a finite nonnegative alphabet, and positive definite links. -/
theorem family {l w : ℕ} {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ}
    (g : Data l) (s : ℚ) (hl : 0 < l) (heven : Even l) (hs : 0 < s) (hs1 : s ≤ 1)
    (h : Construction levels bVals rVals w g) (hF : ‖realF g s‖ ≤ 1) :
    Family (alphabet l s bVals rVals) (w + 1) (fixed s levels) (cross s)
      (g.H s (xi l)).encode := by
  let H := g.H s (xi l)
  let a := alphabet l s bVals rVals
  have ha (q : ℚ) (hq : q ∈ rawAlphabet l s bVals rVals) (h0 : 0 ≤ q) : q ∈ a :=
    Finset.mem_filter.mpr ⟨hq, h0⟩
  have hz : (0 : ℚ) ∈ a := ha 0 (by simp [rawAlphabet]) le_rfl
  have hunit : (1 : ℚ) ∈ a := ha 1 (by simp [rawAlphabet]) zero_le_one
  have hcross_pos : 0 < cross s := by
    have hpow : s ^ 12 ≤ 1 := pow_le_one₀ hs.le hs1
    unfold cross
    linarith
  have hcross_le : cross s ≤ 2 := by
    have hpow : 0 ≤ s ^ 12 := pow_nonneg hs.le _
    unfold cross
    linarith
  have hcross_mem : cross s ∈ a := ha _ (by simp [rawAlphabet]) hcross_pos.le
  have hlq : 0 < (l : ℚ) := by exact_mod_cast hl
  have hxi : 0 < xi l := by unfold xi; positivity
  have hxi_bound : xi l * (l : ℚ) ≤ 1 := by
    unfold xi
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hsecond_pos (i : Fin l) : 0 < second s i := by
    unfold second level
    positivity
  have hsecond_le (i : Fin l) : second s i ≤ 2 := by
    have hi : level i ≤ (l : ℚ) := by
      unfold level
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hbound := (mul_le_mul_of_nonneg_left hi hxi.le).trans hxi_bound
    unfold second
    have hnonneg : 0 ≤ 1 + xi l * level i := by unfold level; positivity
    refine (mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs1) hnonneg).trans ?_
    linarith
  have hsecond_mem (i : Fin l) : second s i ∈ a := by
    apply ha _ _ (hsecond_pos i).le
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h12 : H.h12 = diagonal (fixed s levels (l * g.m)) := by
    change s ^ 6 • (1 + xi l • g.A) = _
    rw [h.a_eq]
    ext i j
    by_cases hij : i = j <;> simp [hij, fixed, second, level, smul_eq_mul]
  have h21 : H.h21 = cross s • 1 := rfl
  have h22_entry (i j : Fin (l * g.m)) :
      H.h22 i j = last l s ((1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ) i j) (g.B i j) (g.R i j) := rfl
  let E : Sq (l * g.m) := H.h22.map ((↑) : ℚ → ℝ)
  have h22_real : E = 1 - ((s : ℝ)^12 / 2) • realF g s := by
    ext i j
    have hc : (((1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ) i j : ℚ) : ℝ) = (1 : Sq (l * g.m)) i j := by
      by_cases hij : i = j
      · subst j
        simp
      · rw [one_apply_ne hij, one_apply_ne hij, Rat.cast_zero]
    change (H.h22 i j : ℝ) = (1 : Sq (l * g.m)) i j -
      ((s : ℝ)^12 / 2) * ((xi l ^ 2 * (s * g.B i j + s ^ 2 * g.R i j) : ℚ) : ℝ)
    rw [h22_entry i j]
    simp only [last, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, hc]
  have hFs : (realF g s)ᵀ = realF g s := by
    ext i j
    have hb : g.B j i = g.B i j := congrArg (fun M => M i j) h.b_symm
    have hr : g.R j i = g.R i j := by
      by_cases hij : i = j
      · subst j
        rfl
      · rw [h.r_offdiag j i (Ne.symm hij), h.r_offdiag i j hij]
    change ((xi l ^ 2 * (s * g.B j i + s ^ 2 * g.R j i) : ℚ) : ℝ) =
      ((xi l ^ 2 * (s * g.B i j + s ^ 2 * g.R i j) : ℚ) : ℝ)
    rw [hb, hr]
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hpowR : (s : ℝ)^12 ≤ 1 := pow_le_one₀ hsR.le hs1R
  have h22_pos : E.PosDef := by
    rw [h22_real]
    apply posDef_one_sub_smul _ hFs hF _ (by positivity)
    linarith
  have h22_norm : ‖E‖ ≤ 2 := by
    have hone : ‖(1 : Sq (l * g.m))‖ ≤ 1 := by
      rw [← diagonal_one]
      exact norm_diagonal_le _ zero_le_one fun i => by simp
    rw [h22_real]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hF (show 0 ≤ (s : ℝ)^12 / 2 by positivity)
    linarith
  have h22_offdiag (i j : Fin (l * g.m)) (hij : i ≠ j) :
      H.h22 i j = last l s 0 (g.B i j) 0 := by
    rw [h22_entry, one_apply_ne hij, h.r_offdiag i j hij]
  have p11 : LinkProperties a (w + 1) H.h11 := by
    change LinkProperties a (w + 1) (1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ)
    rw [← diagonal_one]
    exact diagonal_properties _ (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => hunit) hz
  have p12 : LinkProperties a (w + 1) H.h12 := by
    rw [h12]
    exact diagonal_properties _ (fun i => hsecond_pos _) (fun i => hsecond_le _)
      (fun i => hsecond_mem _) hz
  have p21 : LinkProperties a (w + 1) H.h21 := by
    have he : H.h21 = diagonal (fun _ : Fin (l * g.m) => cross s) := by
      change cross s • (1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ) = _
      ext i j
      by_cases hij : i = j <;> simp [hij, smul_eq_mul]
    rw [he]
    exact diagonal_properties _ (fun _ => hcross_pos) (fun _ => hcross_le) (fun _ => hcross_mem) hz
  have p22 : LinkProperties a (w + 1) H.h22 := by
    refine ⟨h22_pos, h22_norm, ?_, ?_⟩
    · exact support_bound (d := l * g.m) H.h22 g.B (fun i j hij hb => by
        rw [h22_offdiag i j hij, hb]
        simp [last]) h.b_sparse
    · intro i j
      change Fin (l * g.m) at i j
      apply ha
      · apply Finset.mem_union.mpr
        right
        apply Finset.mem_image.mpr
        refine ⟨(((1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ) i j), g.B i j, g.R i j), ?_, ?_⟩
        · have hone : (1 : Matrix (Fin (l * g.m)) (Fin (l * g.m)) ℚ) i j ∈ ({0, 1} : Finset ℚ) := by
            by_cases hij : i = j
            · subst j
              rw [one_apply_eq]
              simp
            · rw [one_apply_ne hij]
              simp
          simp only [Finset.mem_product]
          exact ⟨hone, h.b_entries i j, h.r_entries i j⟩
        · exact (h22_entry i j).symm
      · by_cases hij : i = j
        · subst j
          have hp : (0 : ℝ) ≤ (H.h22.map ((↑) : ℚ → ℝ)) i i := h22_pos.diag_pos.le
          change (0 : ℝ) ≤ (H.h22 i i : ℝ) at hp
          exact_mod_cast hp
        · rw [h22_offdiag i j hij]
          simp only [last, mul_zero, add_zero, zero_sub, neg_nonneg]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (mul_nonpos_of_nonneg_of_nonpos hs.le (h.b_offdiag i j hij)))
  have props (j : Fin 4) : LinkProperties a (w + 1) (H.link j) := by
    fin_cases j
    · exact p11
    · exact p12
    · exact p21
    · exact p22
  have hdim : 0 < H.d := Nat.mul_pos hl g.positive
  have hdim_even : Even H.d := heven.mul_right g.m
  change Family a (w + 1) (fixed s levels) (cross s) H.encode
  have hdecode : H.encode.channel = H := Input.channel_encode H
  refine ⟨H.encode_hasCorrectLength, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdecode]
    exact hdim
  · rw [hdecode]
    exact hdim_even
  · exact fun _ hq => (Finset.mem_filter.mp hq).2
  · rw [hdecode]
    exact fun j => (props j).1
  · rw [hdecode]
    exact fun j => (props j).2.1
  · rw [hdecode]
    exact fun j => (props j).2.2.1
  · rw [hdecode]
    exact fun j => (props j).2.2.2
  · rw [hdecode]
  · rw [hdecode]
    exact h12
  · rw [hdecode]
    exact h21

namespace Construction

variable {l w : ℕ} {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ}
    {g : Data l}

theorem D_bounds (h : Construction levels bVals rVals w g) (hl : 0 < l) (k : ℕ) :
    let D := g.lift k (1 + xi l • g.A)
    Dᵀ = D ∧ (D - 1).PosSemidef ∧ ‖D‖ ≤ 101 / 100 := by
  let v : Fin (l * g.m) → ℚ := fun i => 1 + xi l * level (levels (l * g.m) i)
  have he : 1 + xi l • g.A = diagonal v := by
    rw [h.a_eq]
    ext i j
    by_cases hij : i = j <;> simp [hij, v, level, smul_eq_mul]
  let a : Fin (l * g.m * k) → ℝ := (g.H 0 0).liftLevels k v
  have ha (i : Fin (l * g.m * k)) : 1 ≤ a i ∧ a i ≤ 101 / 100 := by
    let j := (finProdFinEquiv.symm i).1
    let c := levels (l * g.m) j
    have hc : level c ≤ (l : ℚ) := by
      unfold level
      exact_mod_cast Nat.succ_le_of_lt c.isLt
    have hlq : 0 < (l : ℚ) := by exact_mod_cast hl
    have hx : 0 < xi l := by unfold xi; positivity
    have hxl : xi l * (l : ℚ) = 1 / 100 := by
      unfold xi
      field_simp
    have hq : (1 : ℚ) ≤ v j := by
      unfold v level
      have hnonneg : 0 ≤ xi l * (((levels (l * g.m) j).val : ℚ) + 1) := by positivity
      linarith
    have hq' : v j ≤ 101 / 100 := by
      change 1 + xi l * level c ≤ _
      have hbound := (mul_le_mul_of_nonneg_left hc hx.le).trans_eq hxl
      linarith
    change 1 ≤ (v j : ℝ) ∧ (v j : ℝ) ≤ 101 / 100
    refine ⟨by exact_mod_cast hq, ?_⟩
    have hc' : (v j : ℝ) ≤ ((101 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hq'
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hc'
  have he' : g.lift k (diagonal v) = diagonal a := (g.H 0 0).lift_diagonal k v
  dsimp only
  rw [he, he']
  change (diagonal a)ᵀ = diagonal a ∧ (diagonal a - 1).PosSemidef ∧ ‖diagonal a‖ ≤ 101 / 100
  refine ⟨diagonal_transpose _, ?_, ?_⟩
  · rw [← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    exact fun i => sub_nonneg.mpr (ha i).1
  · apply norm_diagonal_le _ (by norm_num)
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (ha i).1)]
    exact (ha i).2

theorem F_bounds (h : Construction levels bVals rVals w g) (s : ℚ)
    (hf : ‖realF g s‖ ≤ 1) (k : ℕ) :
    let F := g.lift k (xi l ^ 2 • (s • g.B + s ^ 2 • g.R))
    Fᵀ = F ∧ ‖F‖ ≤ 1 := by
  let M := xi l ^ 2 • (s • g.B + s ^ 2 • g.R)
  have hr : g.Rᵀ = g.R := by
    ext i j
    change g.R j i = g.R i j
    by_cases hij : i = j
    · subst j
      rfl
    · rw [h.r_offdiag j i (Ne.symm hij), h.r_offdiag i j hij]
  have hm : Mᵀ = M := by
    simp only [M, transpose_smul, transpose_add, h.b_symm, hr]
  change (g.lift k M)ᵀ = g.lift k M ∧ ‖g.lift k M‖ ≤ 1
  refine ⟨?_, ?_⟩
  · exact ((g.H 0 0).lift_transpose k M).symm.trans (congrArg (g.lift k) hm)
  · exact (Channel.lift_norm_le (g.H 0 0) k M).trans hf

end Construction

end Capacity.Promise
