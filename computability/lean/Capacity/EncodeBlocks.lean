import Capacity.BlockMatrix
import Capacity.Uniform

/-! Rational coefficients for a family of sparse projection games. -/

namespace Capacity.EncodeBlocks
open Matrix

abbrev Couplings (l m : ℕ) := Fin l → Fin l → Matrix (Fin m) (Fin m) ℚ
abbrev Fields (l m : ℕ) := Fin l → Fin m → ℚ

variable {l m : ℕ}

/-- The site of a coordinate, using the same fixed rule for every dimension. -/
def levels (hl : 0 < l) (d : ℕ) (i : Fin d) : Fin l :=
  ⟨(i.val / (d/l)) % l, Nat.mod_lt _ hl⟩

theorem levels_mul (hl : 0 < l) (i : Fin (l*m)) :
    levels hl (l*m) i = (finProdFinEquiv.symm i).1 := by
  apply Fin.ext
  change (i.val / (l*m/l)) % l = i.val / m
  have hd : l*m/l = m := by rw [Nat.mul_comm l m, Nat.mul_div_cancel _ hl]
  rw [hd]
  exact Nat.mod_eq_of_lt (finProdFinEquiv.symm i).1.isLt

def level (i : Fin (l*m)) : ℚ := ((finProdFinEquiv.symm i).1.val : ℚ) + 1

def A (l m : ℕ) : Matrix (Fin (l*m)) (Fin (l*m)) ℚ := diagonal level

/-- Above the site diagonal use the coupling. Below it use the negative transpose. -/
def K (b : Couplings l m) : Matrix (Fin (l*m)) (Fin (l*m)) ℚ := fun a c =>
  let (i,x) := finProdFinEquiv.symm a
  let (j,y) := finProdFinEquiv.symm c
  if i < j then b i j x y else if j < i then -b j i y x else 0

def B (b : Couplings l m) : Matrix (Fin (l*m)) (Fin (l*m)) ℚ := fun a c =>
  (level c - level a) * K b a c

def R (r : Fields l m) : Matrix (Fin (l*m)) (Fin (l*m)) ℚ :=
  diagonal (fun a => r (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)

@[simp] theorem level_apply (i : Fin l) (x : Fin m) :
    level (finProdFinEquiv (i,x)) = (i.val : ℚ) + 1 := by
  simp only [level, Equiv.symm_apply_apply]

@[simp] theorem K_apply (b : Couplings l m) (i j : Fin l) (x y : Fin m) :
    K b (finProdFinEquiv (i,x)) (finProdFinEquiv (j,y)) =
      if i < j then b i j x y else if j < i then -b j i y x else 0 := by
  simp only [K, Equiv.symm_apply_apply]

theorem B_upper (b : Couplings l m) (i j : Fin l) (x y : Fin m) (h : i < j) :
    B b (finProdFinEquiv (i,x)) (finProdFinEquiv (j,y)) =
      ((j.val : ℚ) - i.val) * b i j x y := by
  simp only [B, level_apply, add_sub_add_right_eq_sub, K_apply, ite_eq_left h]

theorem B_lower (b : Couplings l m) (i j : Fin l) (x y : Fin m) (h : j < i) :
    B b (finProdFinEquiv (i,x)) (finProdFinEquiv (j,y)) =
      ((i.val : ℚ) - j.val) * b j i y x := by
  simp only [B, level_apply, add_sub_add_right_eq_sub, K_apply, ite_eq_right (not_lt_of_ge h.le), ite_eq_left h]
  ring

@[simp] theorem B_site (b : Couplings l m) (i : Fin l) (x y : Fin m) :
    B b (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0 := by
  simp only [B, level_apply, sub_self, zero_mul]

theorem B_symm (b : Couplings l m) : (B b)ᵀ = B b := by
  ext a c
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
  rw [transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [B_lower _ _ _ _ _ hij, B_upper _ _ _ _ _ hij]
  · simp
  · rw [B_upper _ _ _ _ _ hij, B_lower _ _ _ _ _ hij]

theorem K_skew (b : Couplings l m) : (K b)ᵀ = -K b := by
  ext a c
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
  rw [transpose_apply, Matrix.neg_apply, K_apply, K_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, not_lt_of_ge hij.le]
  · simp
  · simp [hij, not_lt_of_ge hij.le]

abbrev data (hm : 0 < m) (b : Couplings l m) (r : Fields l m) (b₀ : ℚ) : Data l where
  m := m
  positive := hm
  A := A l m
  B := B b
  K := K b
  R := R r
  zeroTrace := by simp [Matrix.trace, B]
  b := b₀

variable (hm : 0 < m) (b : Couplings l m) (r : Fields l m) (b₀ : ℚ)

theorem data_A : (data hm b r b₀).A = diagonal (data hm b r b₀).siteLevels := rfl

theorem comm : (data hm b r b₀).B =
    (data hm b r b₀).K * (data hm b r b₀).A - (data hm b r b₀).A * (data hm b r b₀).K := by
  change B b = K b * A l m - A l m * K b
  ext a c
  simp only [B, A, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

theorem skew : (data hm b r b₀).Kᵀ = -(data hm b r b₀).K := K_skew b

theorem zero_site (i : Fin l) (x y : Fin m) :
    (data hm b r b₀).K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0 := by
  change K b _ _ = _
  simp only [K_apply, lt_self_iff_false, ↓reduceIte]

theorem distinct (hl : 0 < l) (a c : Fin (l*m))
    (h : Uniform.levelsQ (levels hl) (l*m) a = Uniform.levelsQ (levels hl) (l*m) c) :
    (data hm b r b₀).K a c = 0 := by
  have he : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm c).1 := by
    apply Fin.ext
    have hh : ((finProdFinEquiv.symm a).1.val : ℚ) =
      ((finProdFinEquiv.symm c).1.val : ℚ) := by
      unfold Uniform.levelsQ at h
      rw [levels_mul, levels_mul, add_right_cancel_iff] at h
      exact h
    exact_mod_cast hh
  change K b a c = _
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
  simp only [Equiv.symm_apply_apply] at he
  subst j
  exact zero_site hm b r b₀ i x y

theorem siteBlock_K_upper (k : ℕ) {i j : Fin l} (h : i < j)
    (x y : Fin m × Fin k) :
    let g := data hm b r b₀
    g.siteBlock k (g.lift k g.K) i j x y =
      if x.2 = y.2 then (b i j x.1 y.1 : ℝ) else 0 := by
  dsimp only
  rw [Data.siteBlock_lift]
  change (if x.2 = y.2 then (K b _ _ : ℝ) else 0) = _
  rw [K_apply, ite_eq_left h]

theorem siteBlock_R_diag (k : ℕ) (i : Fin l) :
    let g := data hm b r b₀
    g.siteBlock k (g.lift k g.R) i i = diagonal (fun x => (r i x.1 : ℝ)) := by
  dsimp only
  ext x y
  rw [Data.siteBlock_lift]
  by_cases h : x = y
  · subst y
    simp only [R, diagonal_apply_eq, Equiv.symm_apply_apply, ↓reduceIte]
  · rw [diagonal_apply_ne _ h]
    by_cases ht : x.2 = y.2
    · have hp : x.1 ≠ y.1 := fun hh => h (Prod.ext hh ht)
      have hn : finProdFinEquiv (i,x.1) ≠ finProdFinEquiv (i,y.1) :=
        fun he => hp (congrArg Prod.snd (finProdFinEquiv.injective he))
      rw [ite_eq_left ht, R, diagonal_apply_ne _ hn, Rat.cast_zero]
    · simp [ht]


/-- The nonzero entries occupy at most one position in each row and column. -/
def PartialPermutation (M : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  (∀ x y z, M x y ≠ 0 → M x z ≠ 0 → y = z) ∧
  (∀ x y z, M y x ≠ 0 → M z x ≠ 0 → y = z)

theorem sparse (b : Couplings l m) (hp : ∀ i j, i < j → PartialPermutation (b i j))
    (a : Fin (l*m)) :
    (Finset.univ.filter fun c => B b a c ≠ 0).card ≤ l := by
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  calc
    _ ≤ (Finset.univ : Finset (Fin l)).card := by
      apply Finset.card_le_card_of_injOn (fun c => (finProdFinEquiv.symm c).1)
      · intro c _
        exact Finset.mem_univ _
      · intro c hc d hd he
        have hbc := (Finset.mem_filter.mp hc).2
        have hbd := (Finset.mem_filter.mp hd).2
        obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
        obtain ⟨⟨j',z⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective d
        simp only [Equiv.symm_apply_apply] at he
        subst j'
        rcases lt_trichotomy i j with hij | rfl | hij
        · rw [B_upper _ _ _ _ _ hij] at hbc hbd
          exact congrArg (fun u => finProdFinEquiv (j,u))
            ((hp i j hij).1 x y z (fun h => hbc (by rw [h, mul_zero]))
              (fun h => hbd (by rw [h, mul_zero])))
        · exact False.elim (hbc (B_site b i x y))
        · rw [B_lower _ _ _ _ _ hij] at hbc hbd
          exact congrArg (fun u => finProdFinEquiv (j,u))
            ((hp j i hij).2 x y z (fun h => hbc (by rw [h, mul_zero]))
              (fun h => hbd (by rw [h, mul_zero])))
    _ = l := Fintype.card_fin l

theorem B_nonpos (b : Couplings l m)
    (hn : ∀ i j, i < j → ∀ x y, b i j x y ≤ 0) (a c : Fin (l*m)) : B b a c ≤ 0 := by
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [B_upper _ _ _ _ _ hij]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hij.le)) (hn i j hij x y)
  · rw [B_site]
  · rw [B_lower _ _ _ _ _ hij]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hij.le)) (hn j i hij y x)

/-- Every possible level difference times an entry of a coupling. -/
def bAlphabet (l : ℕ) (vals : Finset ℚ) : Finset ℚ :=
  insert 0 ((Finset.univ ×ˢ Finset.univ ×ˢ vals).image
    (fun p : Fin l × Fin l × ℚ => ((p.2.1.val : ℚ) - p.1.val) * p.2.2))

private theorem mem_bAlphabet (vals : Finset ℚ) (i j : Fin l) {v : ℚ} (hv : v ∈ vals) :
    ((j.val : ℚ) - i.val) * v ∈ bAlphabet l vals := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨(i,j,v), ?_, rfl⟩
  simp [hv]

theorem B_entries (b : Couplings l m) (vals : Finset ℚ)
    (hv : ∀ i j, i < j → ∀ x y, b i j x y ∈ vals)
    (a c : Fin (l*m)) : B b a c ∈ bAlphabet l vals := by
  obtain ⟨⟨i,x⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (finProdFinEquiv (m := l) (n := m)).surjective c
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [B_upper _ _ _ _ _ hij]
    exact mem_bAlphabet vals i j (hv i j hij x y)
  · rw [B_site]
    exact Finset.mem_insert_self _ _
  · rw [B_lower _ _ _ _ _ hij]
    exact mem_bAlphabet vals j i (hv j i hij y x)

theorem construction (hl : 0 < l) (bVals rVals : Finset ℚ)
    (hp : ∀ i j, i < j → PartialPermutation (b i j))
    (hn : ∀ i j, i < j → ∀ x y, b i j x y ≤ 0)
    (hb : ∀ i j, i < j → ∀ x y, b i j x y ∈ bVals)
    (hr : ∀ i x, r i x ∈ rVals) :
    Promise.Construction (levels hl) (bAlphabet l bVals) (insert 0 rVals) l (data hm b r b₀) := by
  refine ⟨?_, B_symm b, fun a c _ => B_nonpos b hn a c, sparse b hp, ?_, B_entries b bVals hb, ?_⟩
  · change diagonal level = _
    congr 1
    funext a
    unfold level
    rw [levels_mul]
  · exact fun a c h => diagonal_apply_ne _ h
  · intro a c
    change R r a c ∈ insert 0 rVals
    by_cases h : a = c
    · subst c
      rw [R, diagonal_apply_eq]
      exact Finset.mem_insert_of_mem (hr _ _)
    · rw [R, diagonal_apply_ne _ h]
      exact Finset.mem_insert_self _ _

end Capacity.EncodeBlocks
