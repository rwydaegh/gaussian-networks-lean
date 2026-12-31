import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Tauto

/-!
The three entropy inequalities of the parity construction.

Every entropy is in nats per channel use. Subtracting a fixed reference
entropy for each variable preserves submodularity and mutual information
between disjoint groups. In particular the noisy scalar observations can
use their noise entropy as reference. No monotonicity of differential
entropy is assumed.
-/

noncomputable section

namespace Networks.Accounting

open Finset

/-- A normalized, submodular set function on the observations. -/
structure Profile (Ω : Type*) where
  H : Set Ω → ℝ
  empty : H ∅ = 0
  submod : ∀ X Y, H (X ∪ Y) + H (X ∩ Y) ≤ H X + H Y

namespace Profile

variable {Ω ι : Type*} (P : Profile Ω)

def info (X Y : Set Ω) : ℝ := P.H X + P.H Y - P.H (X ∪ Y)

theorem subadd {X Y : Set Ω} (h : Disjoint X Y) :
    P.H (X ∪ Y) ≤ P.H X + P.H Y := by
  simpa only [Set.disjoint_iff_inter_eq_empty.mp h, P.empty, add_zero] using P.submod X Y

theorem info_nonneg {X Y : Set Ω} (h : Disjoint X Y) : 0 ≤ P.info X Y :=
  sub_nonneg.mpr (P.subadd h)

theorem info_comm (X Y : Set Ω) : P.info X Y = P.info Y X := by
  rw [info, info, add_comm, Set.union_comm]

theorem info_mono_left {X X' Y : Set Ω} (hx : X ⊆ X') (hd : Disjoint X' Y) :
    P.info X Y ≤ P.info X' Y := by
  have h := P.submod X' (X ∪ Y)
  rw [← Set.union_assoc, Set.union_eq_self_of_subset_right hx,
    Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_right hx,
    Set.disjoint_iff_inter_eq_empty.mp hd, Set.union_empty] at h
  unfold info
  linarith only [h]

theorem info_mono {X X' Y Y' : Set Ω} (hx : X ⊆ X') (hy : Y ⊆ Y')
    (hd : Disjoint X' Y') : P.info X Y ≤ P.info X' Y' := by
  refine (P.info_mono_left hx (hd.mono_right hy)).trans ?_
  rw [P.info_comm X' Y, P.info_comm X' Y']
  exact P.info_mono_left hy hd.symm

/-- Regroup the four terms before using the Markov condition. This incurs
one joint dependence term per cell. -/
theorem regroup {A B V W : Set Ω} (hab : Disjoint A B) (hvw : Disjoint V W) :
    P.info (A ∪ B) (V ∪ W) ≤ P.info A V + P.info B W + P.info (A ∪ V) (B ∪ W) := by
  unfold info
  rw [show A ∪ B ∪ (V ∪ W) = A ∪ V ∪ (B ∪ W) by ac_rfl]
  linarith only [P.subadd hab, P.subadd hvw]

/-- Subadditivity given a common observation. -/
theorem sum_given (Z : Set Ω) (X : ι → Set Ω)
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (s : Finset ι) :
    P.H (Z ∪ ⋃ i ∈ s, X i) ≤ P.H Z + ∑ i ∈ s, (P.H (Z ∪ X i) - P.H Z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let Y := ⋃ i ∈ s, X i
    have hdis : Disjoint (X a) Y := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hi, hix⟩ := Set.mem_iUnion.mp hi
      exact Set.disjoint_left.mp (hd a i (by rintro rfl; contradiction)) hx hix
    have h := P.submod (Z ∪ X a) (Z ∪ Y)
    rw [show Z ∪ X a ∪ (Z ∪ Y) = Z ∪ (X a ∪ Y) by
          ext x; simp only [Set.mem_union]; tauto,
        ← Set.union_inter_distrib_left, Set.disjoint_iff_inter_eq_empty.mp hdis,
        Set.union_empty] at h
    rw [Finset.sum_insert ha, show (⋃ i ∈ insert a s, X i) = X a ∪ Y by simp [Y]]
    change P.H (Z ∪ Y) ≤ _ at ih
    linarith only [h, ih]

theorem sum_le (X : ι → Set Ω) (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (s : Finset ι) : P.H (⋃ i ∈ s, X i) ≤ ∑ i ∈ s, P.H (X i) := by
  simpa [P.empty] using P.sum_given ∅ X hd s

theorem univ_le [Fintype ι] (X : ι → Set Ω)
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    P.H (⋃ i, X i) ≤ ∑ i, P.H (X i) := by
  simpa using P.sum_le X hd univ

section TotalCorrelation

variable [Fintype Ω] (q : Ω → ℝ) (T : Set Ω → ℝ)
  (h0 : T ∅ = 0) (hSuper : ∀ X Y, T X + T Y ≤ T (X ∪ Y) + T (X ∩ Y))

/-- Sum of the individual entropy excesses in a group. -/
def marginalSum (X : Set Ω) : ℝ := by
  classical
  exact ∑ x, if x ∈ X then q x else 0

@[simp] theorem marginalSum_empty : marginalSum q ∅ = 0 := by simp [marginalSum]

@[simp] theorem marginalSum_singleton (x : Ω) : marginalSum q {x} = q x := by
  classical
  simp [marginalSum]

theorem marginalSum_modular (X Y : Set Ω) :
    marginalSum q (X ∪ Y) + marginalSum q (X ∩ Y) = marginalSum q X + marginalSum q Y := by
  classical
  unfold marginalSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ X <;> by_cases hy : x ∈ Y <;> simp [hx, hy, add_comm]

/-- Joint entropy above the reference is the sum of the marginal
excesses minus total correlation. Both inputs are in nats per use. -/
def ofTC : Profile Ω where
  H X := marginalSum q X - T X
  empty := by simp [h0]
  submod X Y := by
    linarith only [marginalSum_modular q X Y, hSuper X Y]

theorem ofTC_singleton (hs : ∀ x, T {x} = 0) (x : Ω) :
    (ofTC q T h0 hSuper).H {x} = q x := by
  simp [ofTC, hs]

theorem ofTC_info {X Y : Set Ω} (hd : Disjoint X Y) :
    (ofTC q T h0 hSuper).info X Y = T (X ∪ Y) - T X - T Y := by
  have he := marginalSum_modular q X Y
  rw [Set.disjoint_iff_inter_eq_empty.mp hd, marginalSum_empty, add_zero] at he
  simp only [info, ofTC]
  linarith only [he]

end TotalCorrelation

end Profile

/-- Rows are copies of the core. Columns are users. The final observations
are the bypass L, coherent output D and extra link Z. -/
inductive Obs (m k : ℕ)
  | a (row : Fin m) (col : Fin k)
  | b (row : Fin m) (col : Fin k)
  | v (row : Fin m) (col : Fin k)
  | l (row : Fin m) (col : Fin k)
  | d (row : Fin m) (col : Fin k)
  | j
  | z
  deriving DecidableEq, Fintype

variable {m k : ℕ}

def A (a : Fin m) (i : Fin k) : Set (Obs m k) := {.a a i}
def B (a : Fin m) (i : Fin k) : Set (Obs m k) := {.b a i}
def V (a : Fin m) (i : Fin k) : Set (Obs m k) := {.v a i}
def L (a : Fin m) (i : Fin k) : Set (Obs m k) := {.l a i}
def D (a : Fin m) (i : Fin k) : Set (Obs m k) := {.d a i}
def J : Set (Obs m k) := {.j}
def Z : Set (Obs m k) := {.z}

def row (a : Fin m) : Set (Obs m k) := ⋃ i, A a i
def col (i : Fin k) : Set (Obs m k) := ⋃ a, B a i
def side : Set (Obs m k) := J ∪ ⋃ i, col i
def gates : Set (Obs m k) := side ∪ ⋃ a, row a
def dest : Set (Obs m k) := (⋃ a, ⋃ i, L a i) ∪ ⋃ a, ⋃ i, D a i

/-- Side information available at cell (a,i), excluding its core output. -/
def W (a : Fin m) (i : Fin k) : Set (Obs m k) :=
  J ∪ ⋃ b ∈ univ.erase a, B b i

variable (P : Profile (Obs m k))

def rowTC (a : Fin m) : ℝ := (∑ i, P.H (A a i)) - P.H (row a)
/-- The dependence price for a whole row is exactly the total correlation
assigned to that set of labels. -/
theorem rowTC_ofTC (q : Obs m k → ℝ) (T : Set (Obs m k) → ℝ) (h0 : T ∅ = 0)
    (hSuper : ∀ X Y, T X + T Y ≤ T (X ∪ Y) + T (X ∩ Y))
    (hs : ∀ x, T {x} = 0) (a : Fin m) :
    rowTC (Profile.ofTC q T h0 hSuper) a = T (row a) := by
  classical
  have he : Profile.marginalSum q (row a) = ∑ i, q (.a a i) := by
    calc
      _ = ∑ i, Profile.marginalSum q (A a i) := by
        unfold Profile.marginalSum
        rw [Finset.sum_comm (f := fun i x => if x ∈ A a i then q x else 0)]
        apply Finset.sum_congr rfl
        intro x _hx
        cases x <;> simp [row, A]
        rename_i b j
        by_cases hab : a = b
        · simp [hab]
        · simp [hab, Ne.symm hab]
      _ = _ := by simp [A]
  simp [rowTC, A, Profile.ofTC, hs, he]

def colTC (i : Fin k) : ℝ := P.H J + (∑ a, P.H (B a i)) - P.H (J ∪ col i)
def sideTC : ℝ := P.H J + (∑ i, ∑ a, P.H (B a i)) - P.H side
def total : ℝ :=
  P.H J + (∑ i, ∑ a, P.H (B a i)) + (∑ a, ∑ i, P.H (A a i)) - P.H gates

def deficit (d : ℝ) : ℝ := ∑ a, ∑ i, (d - P.H (D a i))

/-- The assumptions to verify for a block code. R is the information
delivered per use. The two cuts use joint entropy above the noise
reference. The Markov condition expresses conditional independence of
V_ai and (B,J) given the entire A row. -/
structure Inputs (d C K j f R : ℝ) : Prop where
  gateCut : R ≤ P.H (gates ∪ Z)
  destCut : R ≤ P.H (dest ∪ Z)
  boundA : ∀ a i, P.H (A a i) ≤ d
  boundB : ∀ a i, P.H (B a i) ≤ d
  boundJ : P.H J ≤ j
  boundZ : P.H Z ≤ f
  boundL : ∀ a i, P.H (L a i) ≤ d
  boundD : ∀ a i, P.H (D a i) ≤ d
  cell : ∀ a i, d - 5 * (d - P.H (D a i)) ≤ P.info (A a i ∪ B a i) (V a i ∪ W a i)
  markov : ∀ a i, P.info (row a ∪ V a i) side = P.info (row a) side
  core : ∀ a, (∑ i, P.info (A a i) (V a i)) ≤ C + K * rowTC P a

private theorem row_disjoint (a b : Fin m) (hne : a ≠ b) :
    Disjoint (row a : Set (Obs m k)) (row b) := by
  simp [Set.disjoint_left, row, A]
  grind

private theorem col_disjoint (i j : Fin k) (hne : i ≠ j) :
    Disjoint (col i : Set (Obs m k)) (col j) := by
  simp [Set.disjoint_left, col, B]
  grind

private theorem row_side (a : Fin m) (i : Fin k) :
    Disjoint (row a ∪ V a i) side := by
  simp [Set.disjoint_left, row, side, col, A, B, V, J]

theorem rowTC_nonneg (a : Fin m) : 0 ≤ rowTC P a := by
  refine sub_nonneg.mpr (P.univ_le (A a) ?_)
  intro i j hij
  simp [A, hij]

theorem rowInfo_nonneg (a : Fin m) : 0 ≤ P.info (row a) side := by
  apply P.info_nonneg
  simp [Set.disjoint_left, row, side, col, A, B, J]

theorem columns_le_side : (∑ i, colTC P i) ≤ sideTC P := by
  have h := P.sum_given J col col_disjoint univ
  simp only [Finset.mem_univ, Set.iUnion_true, Finset.sum_sub_distrib] at h
  unfold colTC sideTC side
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [h]

theorem rows_le_total :
    sideTC P + (∑ a, rowTC P a) + (∑ a, P.info (row a) side) ≤ total P := by
  have h := P.sum_given side row row_disjoint univ
  simp only [Finset.mem_univ, Set.iUnion_true, Finset.sum_sub_distrib] at h
  simp only [rowTC, sideTC, total, gates, Profile.info, Set.union_comm (row _) side,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [h]

theorem insert_side (a : Fin m) (i : Fin k) : B a i ∪ W a i = J ∪ col i := by
  unfold W col
  have he : (⋃ b : Fin m, B b i) = B a i ∪ ⋃ b ∈ univ.erase a, B b i := by
    calc
      _ = ⋃ b ∈ insert a (univ.erase a), B b i := by simp
      _ = _ := by generalize univ.erase a = s; simp
  rw [he]
  ac_rfl

/-- All the dependence of one B label on its side information is paid
for by total correlation within its own column, including J. -/
theorem side_le_column (a : Fin m) (i : Fin k) :
    P.info (B a i) (W a i) ≤ colTC P i := by
  have he := P.sum_le (fun b => B b i) (by intro b c hbc; simp [B, hbc]) (univ.erase a)
  have hw : P.H (W a i) ≤ P.H J + P.H (⋃ b ∈ univ.erase a, B b i) := by
    apply P.subadd
    simp [J, B]
  unfold Profile.info colTC
  rw [insert_side, ← Finset.add_sum_erase univ (fun b => P.H (B b i)) (Finset.mem_univ a)]
  linarith only [he, hw]

variable {P} {d C K j f R : ℝ}

/-- The two pairs (A,V) and (B,W) jointly cost at most the dependence
of the A row on (B,J). This gives coefficient one on the last term. -/
theorem cell_account (h : Inputs P d C K j f R) (a : Fin m) (i : Fin k) :
    d - 5 * (d - P.H (D a i)) ≤
      P.info (A a i) (V a i) + colTC P i + P.info (row a) side := by
  have hab : Disjoint (A a i) (B a i) := by simp [A, B]
  have hvw : Disjoint (V a i) (W a i) := by simp [V, W, B, J]
  refine ((h.cell a i).trans (P.regroup hab hvw)).trans ?_
  refine add_le_add (add_le_add le_rfl (side_le_column P a i)) ?_
  rw [← h.markov a i, insert_side]
  apply P.info_mono _ _ (row_side a i)
  · exact Set.union_subset_union (Set.subset_iUnion (A a) i) (Set.Subset.refl _)
  · exact Set.union_subset_union (Set.Subset.refl _) (Set.subset_iUnion col i)

/-- The row estimate uses the correlated-input converse once. -/
theorem row_account (h : Inputs P d C K j f R) (a : Fin m) :
    (k : ℝ) * d - 5 * (∑ i, (d - P.H (D a i))) ≤
      C + K * rowTC P a + (∑ i, colTC P i) + (k : ℝ) * P.info (row a) side := by
  have hs := Finset.sum_le_sum (s := univ) (fun i _ => cell_account h a i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (5 : ℝ), Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs.trans (add_le_add (add_le_add (h.core a) le_rfl) le_rfl)

/-- Inequality (6). The m copies absorb both the core's dependence price
and the k occurrences of the row dependence in the cell bounds. -/
theorem dependence_bound (h : Inputs P d C K j f R) (hk : k ≤ m) (hK : K ≤ (m : ℝ)) :
    (m : ℝ) * ((k : ℝ) * d - C - total P) ≤ 5 * deficit P d := by
  have hs := Finset.sum_le_sum (s := univ) (fun a _ => row_account h a)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (5 : ℝ), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ K,
    ← Finset.mul_sum _ (fun a => P.info (row a) side) (k : ℝ)] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hrow := mul_le_mul_of_nonneg_right hK
    (Finset.sum_nonneg (s := univ) fun a _ => rowTC_nonneg P a)
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hinfo := mul_le_mul_of_nonneg_right hk'
    (Finset.sum_nonneg (s := univ) fun a _ => rowInfo_nonneg P a)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hcols := mul_le_mul_of_nonneg_left (columns_le_side P) hm
  have hrows := mul_le_mul_of_nonneg_left (rows_le_total P) hm
  unfold deficit
  linarith only [hs, hrow, hinfo, hcols, hrows]

private theorem sum_ceiling {u v : ℕ} {x : Fin u → Fin v → ℝ} (hb : ∀ a i, x a i ≤ d) :
    (∑ a, ∑ i, x a i) ≤ (u : ℝ) * (v : ℝ) * d := by
  have hs := Finset.sum_le_sum (s := univ) (fun a _ =>
    Finset.sum_le_sum (s := univ) (fun i _ => hb a i))
  simpa [mul_assoc] using hs

/-- Inequality (3), the joint gate cut. -/
theorem gate_bound (h : Inputs P d C K j f R) :
    R - f ≤ 2 * (m : ℝ) * (k : ℝ) * d + j - total P := by
  have hgz : Disjoint (gates : Set (Obs m k)) Z := by
    simp [gates, side, row, col, A, B, J, Z]
  have hcut := h.gateCut.trans (P.subadd hgz)
  have hA := sum_ceiling h.boundA
  have hB := sum_ceiling (fun i a => h.boundB a i)
  unfold total
  linarith only [hcut, hA, hB, h.boundJ, h.boundZ]

/-- Every term of the coherent-channel deficit is nonnegative. -/
theorem deficit_nonneg (h : Inputs P d C K j f R) : 0 ≤ deficit P d :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h.boundD a i)

/-- Inequality (4), the destination cut. -/
theorem dest_bound (h : Inputs P d C K j f R) :
    R - f ≤ 2 * (m : ℝ) * (k : ℝ) * d - deficit P d := by
  have hdz : Disjoint (dest : Set (Obs m k)) Z := by simp [dest, D, L, Z]
  have hld : Disjoint (⋃ a, ⋃ i, L a i : Set (Obs m k)) (⋃ a, ⋃ i, D a i) := by
    simp [Set.disjoint_left, L, D]
    grind
  have hcut := h.destCut.trans (P.subadd hdz)
  have hL : P.H (⋃ a, ⋃ i, L a i) ≤ (m : ℝ) * (k : ℝ) * d := by
    refine (P.univ_le (fun a => ⋃ i, L a i) ?_).trans ?_
    · intro a b hab
      simp [Set.disjoint_left, L]
      grind
    refine (Finset.sum_le_sum (fun a _ => P.univ_le (L a) ?_)).trans (sum_ceiling h.boundL)
    intro i j hij
    simp [L, hij]
  have hD : P.H (⋃ a, ⋃ i, D a i) ≤ ∑ a, ∑ i, P.H (D a i) := by
    refine (P.univ_le (fun a => ⋃ i, D a i) ?_).trans ?_
    · intro a b hab
      simp [Set.disjoint_left, D]
      grind
    refine Finset.sum_le_sum (fun a _ => P.univ_le (D a) ?_)
    intro i j hij
    simp [D, hij]
  unfold dest at hcut
  simp only [deficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [hcut, P.subadd hld, hL, hD, h.boundZ]

/-- The blockwise hypotheses for the scalar optimization, in nats. -/
theorem three_bounds (h : Inputs P d C K j f R) (hk : k ≤ m) (hK : K ≤ (m : ℝ)) :
    0 ≤ deficit P d ∧
    R - f ≤ 2 * (m : ℝ) * (k : ℝ) * d + j - total P ∧
    R - f ≤ 2 * (m : ℝ) * (k : ℝ) * d - deficit P d ∧
    (m : ℝ) * ((k : ℝ) * d - C - total P) ≤ 5 * deficit P d :=
  ⟨deficit_nonneg h, gate_bound h, dest_bound h, dependence_bound h hk hK⟩

end Networks.Accounting
