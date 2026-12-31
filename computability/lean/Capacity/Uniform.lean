import Capacity.Perturb
import Capacity.Promise

/-! Dimension-independent operator norm estimates for the sparse block construction. -/
noncomputable section
namespace Capacity
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Uniform
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schur estimate with a common bound for absolute row and column sums. -/
theorem schur (X : Matrix ι ι ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ i, ∑ j, |X i j| ≤ L) (hc : ∀ j, ∑ i, |X i j| ≤ L) :
    ‖X‖ ≤ L := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  change ∑ i, (∑ j, X i j * x j) ^ 2 ≤ L ^ 2 * ∑ j, x j ^ 2
  calc
    _ ≤ ∑ i, L * ∑ j, |X i j| * x j ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun j => X i j * x j)
        (f := fun j => |X i j|) (g := fun j => |X i j| * x j ^ 2)
        (fun j _ => abs_nonneg _) (fun j _ => by positivity) ?_).trans
          (mul_le_mul_of_nonneg_right (hr i) (by positivity))
      intro j _
      rw [mul_pow, ← mul_assoc, ← sq, sq_abs]
    _ ≤ L * ∑ j, L * x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ hL
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, sq]

omit [DecidableEq ι] in
private theorem sparse_sum {f : ι → ℝ} {M : ℝ} {w : ℕ} (hm : 0 ≤ M)
    (hs : (Finset.univ.filter fun i => f i ≠ 0).card ≤ w)
    (he : ∀ i, |f i| ≤ M) : ∑ i, |f i| ≤ (w:ℝ) * M := by
  let S := Finset.univ.filter fun i => f i ≠ 0
  have eq : ∑ i, |f i| = ∑ i ∈ S, |f i| := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hn
    simp only [Finset.mem_filter, hi, true_and, ne_eq, not_not] at hn
    simp [hn]
  rw [eq]
  exact (Finset.sum_le_card_nsmul S _ M (fun i _ => he i)).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hm)

/-- No dimension factor is needed when both row and column supports are bounded. -/
theorem sparse (X : Matrix ι ι ℝ) {M : ℝ} {w : ℕ} (hm : 0 ≤ M)
    (hr : ∀ i, (Finset.univ.filter fun j => X i j ≠ 0).card ≤ w)
    (hc : ∀ j, (Finset.univ.filter fun i => X i j ≠ 0).card ≤ w)
    (he : ∀ i j, |X i j| ≤ M) : ‖X‖ ≤ (w:ℝ) * M :=
  schur X (by positivity) (fun i => sparse_sum hm (hr i) (he i))
    (fun j => sparse_sum hm (hc j) (fun i => he i j))

def entryBound (S : Finset ℚ) : ℝ := ∑ q ∈ S, |(q:ℝ)|

theorem entryBound_nonneg (S : Finset ℚ) : 0 ≤ entryBound S :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem entry_le {S : Finset ℚ} {q : ℚ} (hq : q ∈ S) : |(q:ℝ)| ≤ entryBound S :=
  Finset.single_le_sum (f := fun p : ℚ => |(p:ℝ)|) (fun _ _ => abs_nonneg _) hq

/-- A symmetric sparse rational matrix controls every real matrix dominated
entrywise in absolute value, including the divided coupling matrix. -/
theorem dominated (X : Matrix ι ι ℝ) {B : Matrix ι ι ℚ} {S : Finset ℚ} {w : ℕ}
    (hs : Bᵀ = B) (hr : ∀ i, (Finset.univ.filter fun j => B i j ≠ 0).card ≤ w)
    (he : ∀ i j, B i j ∈ S) (hx : ∀ i j, |X i j| ≤ |(B i j:ℝ)|) :
    ‖X‖ ≤ (w:ℝ) * entryBound S := by
  have h (i : ι) : ∑ j, |(B i j:ℝ)| ≤ (w:ℝ) * entryBound S := by
    refine sparse_sum (entryBound_nonneg S) ?_ (fun j => entry_le (he i j))
    simpa using hr i
  refine schur X (mul_nonneg (Nat.cast_nonneg _) (entryBound_nonneg _)) ?_ ?_
  · exact fun i => (Finset.sum_le_sum fun j _ => hx i j).trans (h i)
  · intro j
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h j)
    have e : B i j = B j i := congrArg (fun M => M j i) hs
    exact (hx i j).trans_eq (by rw [e])

theorem diagonal_bound (X : Matrix ι ι ℝ) {M : ℝ} (hm : 0 ≤ M)
    (hoff : ∀ i j, i ≠ j → X i j = 0) (he : ∀ i, |X i i| ≤ M) :
    ‖X‖ ≤ M := by
  apply schur X hm
  · intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hoff i j (Ne.symm hj), abs_zero])
      (by simp)]
    exact he i
  · intro j
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hoff i j hi, abs_zero]) (by simp)]
    exact he j

/-- Uniform in the block size and the data. -/
def bound (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) : ℝ :=
  let b := (w:ℝ) * entryBound bVals
  let r := entryBound rVals
  let C := 2 * (4 * b ^ 2 + 4 * r)
  max (b * C + (C + r ^ 2) / 2) (Lower.error l b r b)

theorem bound_nonneg (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) :
    0 ≤ bound l bVals rVals w := by
  have := entryBound_nonneg bVals
  have hr := entryBound_nonneg rVals
  unfold bound
  dsimp only
  exact le_sup_of_le_left (by positivity)

def levelsQ {l : ℕ} (levels : ∀ d : ℕ, Fin d → Fin l) (d : ℕ) (i : Fin d) : ℚ :=
  ((levels d i).val : ℚ) + 1

theorem gap {l : ℕ} (levels : ∀ d : ℕ, Fin d → Fin l) (d : ℕ)
    (i j : Fin d) (h : levelsQ levels d i ≠ levelsQ levels d j) :
    1 ≤ (levelsQ levels d i - levelsQ levels d j) ^ 2 := by
  have hn : (levels d i).val ≠ (levels d j).val := by
    intro e
    apply h
    simp [levelsQ, e]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hh : levelsQ levels d i + 1 ≤ levelsQ levels d j := by
      unfold levelsQ
      exact_mod_cast Nat.add_le_add_right hlt 1
    nlinarith
  · have hh : levelsQ levels d j + 1 ≤ levelsQ levels d i := by
      unfold levelsQ
      exact_mod_cast Nat.add_le_add_right hgt 1
    nlinarith

theorem direction_entry {l : ℕ} (g : Data l) (a : Fin (l*g.m) → ℚ)
    (ha : g.A = diagonal a) (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j)^2)
    (hb : g.B = g.K * g.A - g.A * g.K) (hs : g.Bᵀ = g.B) (i j : Fin (l*g.m)) :
    |g.direction a i j| ≤ |g.B i j| := by
  have e : g.B i j = g.B j i := congrArg (fun M => M j i) hs
  rw [e, hb, ha, Matrix.sub_apply, mul_diagonal, diagonal_mul, mul_comm (a j),
    ← mul_sub, Data.direction, of_apply, abs_div, abs_mul]
  by_cases h : a i = a j
  · simp [h]
  · rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)), mul_assoc, ← sq, sq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (gap i j h)

def fBound (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) : ℝ :=
  (Promise.xi l : ℝ) ^ 2 * ((w:ℝ) * entryBound bVals + entryBound rVals)

theorem fBound_nonneg (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) :
    0 ≤ fBound l bVals rVals w := by
  have := entryBound_nonneg bVals
  have hr := entryBound_nonneg rVals
  unfold fBound
  positivity

def radius (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) : ℝ :=
  1 / (1 + fBound l bVals rVals w)

theorem radius_pos (l : ℕ) (bVals rVals : Finset ℚ) (w : ℕ) :
    0 < radius l bVals rVals w := by
  have := fBound_nonneg l bVals rVals w
  unfold radius
  positivity

end Uniform

namespace Promise.Construction
open Capacity.Uniform
variable {l w : ℕ} {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ}
    {g : Data l} (h : Construction levels bVals rVals w g)
include h

theorem norm_B : ‖(g.H 0 0).realLink g.B‖ ≤ (w:ℝ) * entryBound bVals :=
  dominated _ h.b_symm h.b_sparse h.b_entries (fun _ _ => le_rfl)

theorem norm_R : ‖(g.H 0 0).realLink g.R‖ ≤ entryBound rVals := by
  refine diagonal_bound (ι := Fin (l*g.m)) _ (entryBound_nonneg _) ?_ (fun i => entry_le (h.r_entries i i))
  intro i j hij
  change (g.R i j:ℝ) = 0
  rw [h.r_offdiag i j hij, Rat.cast_zero]

theorem norm_A : ‖(g.H 0 0).realLink g.A‖ ≤ (l:ℝ) := by
  refine diagonal_bound (ι := Fin (l*g.m)) _ (Nat.cast_nonneg _) ?_ ?_
  · intro i j hij
    change (g.A i j:ℝ) = 0
    rw [h.a_eq, diagonal_apply_ne _ hij, Rat.cast_zero]
  · intro i
    change |(g.A i i:ℝ)| ≤ _
    rw [h.a_eq, diagonal_apply_eq, abs_of_nonneg (by positivity)]
    exact_mod_cast (levels (l * g.m) i).isLt

theorem norm_direction (hb : g.B = g.K * g.A - g.A * g.K) :
    ‖(g.H 0 0).realLink (g.direction (levelsQ levels (l*g.m)))‖ ≤
      (w:ℝ) * entryBound bVals := by
  refine dominated (ι := Fin (l*g.m)) _ h.b_symm h.b_sparse h.b_entries fun i j => ?_
  change |(g.direction (levelsQ levels (l*g.m)) i j : ℝ)| ≤ |(g.B i j:ℝ)|
  norm_cast
  exact direction_entry g (levelsQ levels (l*g.m)) h.a_eq (gap levels (l*g.m)) hb h.b_symm i j

theorem perturbConstant_le (hb : g.B = g.K * g.A - g.A * g.K) :
    g.perturbConstant (levelsQ levels (l*g.m)) ≤ bound l bVals rVals w := by
  have ha := h.norm_A
  have hb' := h.norm_B
  have hr := h.norm_R
  have hy := h.norm_direction hb
  have nb := entryBound_nonneg bVals
  have nr := entryBound_nonneg rVals
  unfold Data.perturbConstant Data.perturbUpperConstant Data.perturbLowerConstant
    Tangent.upperConstant Lower.error bound
  dsimp only [Lower.error]
  gcongr

theorem perturbation (hb : g.B = g.K * g.A - g.A * g.K) (hk : g.Kᵀ = -g.K)
    (hz : ∀ i j, levelsQ levels (l*g.m) i = levelsQ levels (l*g.m) j → g.K i j = 0)
    {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {C : ℝ} (hc : bound l bVals rVals w ≤ C) :
    g.Perturbation s C :=
  g.perturbation s _ h.a_eq (gap levels (l*g.m)) hb hk hz hs hs1
    ((h.perturbConstant_le hb).trans hc)

theorem norm_F {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖realF g s‖ ≤ (s:ℝ) * fBound l bVals rVals w := by
  have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs1' : (s:ℝ) ≤ 1 := by exact_mod_cast hs1
  let B : Sq (l*g.m) := (g.H 0 0).realLink g.B
  let R : Sq (l*g.m) := (g.H 0 0).realLink g.R
  have e : realF g s = (xi l : ℝ) ^ 2 • ((s:ℝ) • B + (s:ℝ) ^ 2 • R) := by
    ext i j
    simp only [realF, B, R, Channel.realLink, Matrix.map_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_add]
  rw [e, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have he := norm_add_le ((s:ℝ) • B) ((s:ℝ) ^ 2 • R)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs', Real.norm_of_nonneg (sq_nonneg _)] at he
  have hB : ‖B‖ ≤ (w:ℝ) * entryBound bVals := h.norm_B
  have hR : ‖R‖ ≤ entryBound rVals := h.norm_R
  have hsq : (s:ℝ)^2 ≤ (s:ℝ) := by nlinarith
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  unfold fBound
  rw [mul_left_comm (s:ℝ), mul_add (s:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB hs')
    (mul_le_mul hsq hR (norm_nonneg _) hs')) (sq_nonneg _)

theorem norm_F_le_one {s : ℚ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : (s:ℝ) ≤ radius l bVals rVals w) : ‖realF g s‖ ≤ 1 := by
  have hn := fBound_nonneg l bVals rVals w
  have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have he := (le_div_iff₀ (by positivity : 0 < 1 + fBound l bVals rVals w)).mp hδ
  apply (h.norm_F hs hs1).trans
  linarith

end Promise.Construction
end Capacity
