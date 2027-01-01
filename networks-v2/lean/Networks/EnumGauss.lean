import Networks.EnumGaussGrid
import Networks.EnumGaussExp
import Networks.EnumGaussNormal

/-!
A uniform rational lower approximation to standard Gaussian interval masses.

Use the endpoint with greater square in each of k+1 equal subintervals.
The lower approximations to the exponential and normalizing constant can
use the same stage k, even though the endpoints change at every stage.
-/

namespace Networks.Enum

open Capacity Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace GaussGrid

private abbrev Input := (QCode × QCode) × ℕ

private def binWidth (p : Input) : QCode :=
  QCode.mul (QCode.add p.1.2 (QCode.mul (0,1,0) p.1.1)) (1,0,p.2)

private theorem binWidth_comp : Computable binWidth :=
  QCode.mul_comp.comp (QCode.add_comp.comp (Computable.snd.comp Computable.fst)
    (QCode.mul_comp.comp (Computable.const (0,1,0)) (Computable.fst.comp Computable.fst)))
    ((Computable.const 1).pair ((Computable.const 0).pair Computable.snd))

private theorem binWidth_val (a b : QCode) (k : ℕ) :
    ((binWidth ((a,b),k)).val : ℝ) = width a.val b.val k := by
  have hn : QCode.val (0,1,0) = -1 := by norm_num [QCode.val]
  have hw : QCode.val (1,0,k) = 1 / (k + 1 : ℚ) := by simp [QCode.val]
  simp only [binWidth, QCode.val_mul, QCode.val_add, hn, hw, width]
  push_cast
  ring

private def endpoint (p : Input) (i : ℕ) : QCode :=
  QCode.add p.1.1 (QCode.mul (i,0,0) (binWidth p))

private theorem endpoint_comp : Computable₂ endpoint :=
  Computable₂.mk (QCode.add_comp.comp (Computable.fst.comp
    (Computable.fst.comp Computable.fst))
    (QCode.mul_comp.comp (Computable.snd.pair (Computable.const (0,0)))
      (binWidth_comp.comp Computable.fst)))

private theorem endpoint_val (a b : QCode) (k i : ℕ) :
    ((endpoint ((a,b),k) i).val : ℝ) = edge a.val b.val k i := by
  have h : QCode.val (i,0,0) = i := by simp [QCode.val]
  simp only [endpoint, QCode.val_add, QCode.val_mul, h, Rat.cast_add, Rat.cast_mul,
    binWidth_val, Rat.cast_natCast, edge]

private def sqMax (x y : QCode) : QCode :=
  let u := QCode.mul x x
  let v := QCode.mul y y
  cond (decide (u.val < v.val)) v u

private theorem sqMax_comp : Computable₂ sqMax := by
  have hu : Computable (fun p : QCode × QCode => QCode.mul p.1 p.1) :=
    QCode.mul_comp.comp Computable.fst Computable.fst
  have hv : Computable (fun p : QCode × QCode => QCode.mul p.2 p.2) :=
    QCode.mul_comp.comp Computable.snd Computable.snd
  exact Computable₂.mk (Computable.cond (QCode.lt_comp.comp hu hv) hv hu)

private theorem sqMax_val (x y : QCode) :
    ((sqMax x y).val : ℝ) = max ((x.val : ℝ)^2) ((y.val : ℝ)^2) := by
  have h : (sqMax x y).val = max (x.val * x.val) (y.val * y.val) := by
    by_cases h : x.val * x.val < y.val * y.val
    · simp [sqMax, h, max_eq_right h.le]
    · simp [sqMax, h, max_eq_left (le_of_not_gt h)]
  rw [h, Rat.cast_max, Rat.cast_mul, Rat.cast_mul, sq, sq]

private def exponent (p : Input) (i : ℕ) : QCode :=
  QCode.mul (0,1,1) (sqMax (endpoint p i) (endpoint p (i+1)))

private theorem exponent_comp : Computable₂ exponent :=
  Computable₂.mk (QCode.mul_comp.comp (Computable.const (0,1,1))
    (sqMax_comp.comp (endpoint_comp.comp Computable.fst Computable.snd)
      (endpoint_comp.comp Computable.fst (Computable.succ.comp Computable.snd))))

private theorem exponent_val (a b : QCode) (k i : ℕ) :
    ((exponent ((a,b),k) i).val : ℝ) =
      -(max ((edge a.val b.val k i)^2) ((edge a.val b.val k (i+1))^2)) / 2 := by
  have h : QCode.val (0,1,1) = -1 / 2 := by norm_num [QCode.val]
  rw [exponent, QCode.val_mul, h, Rat.cast_mul, sqMax_val, endpoint_val, endpoint_val]
  push_cast
  ring

private def height (p : Input) (i : ℕ) : QCode :=
  QCode.mul (gaussNormal p.2) (gaussExp (exponent p i, p.2))

private theorem height_comp : Computable₂ height :=
  Computable₂.mk (QCode.mul_comp.comp (gaussNormal_comp.comp (Computable.snd.comp Computable.fst))
    (gaussExp_comp.comp ((exponent_comp.comp Computable.fst Computable.snd).pair
      (Computable.snd.comp Computable.fst))))

private theorem height_bounds (a b : QCode) (k i : ℕ) (x : ℝ)
    (hx : x ∈ cell a.val b.val k i) :
    0 ≤ ((height ((a,b),k) i).val : ℝ) ∧
      ((height ((a,b),k) i).val : ℝ) ≤ gaussianPDFReal 0 1 x := by
  have hq : ((exponent ((a,b),k) i).val : ℝ) ≤ -x^2 / 2 := by
    rw [exponent_val]
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num)
    rcases le_total x 0 with hn | hp
    · apply le_max_of_le_left
      nlinarith [hx.1]
    · apply le_max_of_le_right
      exact pow_le_pow_left₀ hp hx.2.le 2
  obtain ⟨hl,hu⟩ := gaussNormal_spec k
  obtain ⟨h0,h1⟩ := gaussExp_spec (exponent ((a,b),k) i) k
  rw [height, QCode.val_mul, Rat.cast_mul]
  have hl' : 0 ≤ ((gaussNormal k).val : ℝ) := by exact_mod_cast hl
  have h0' : 0 ≤ ((gaussExp (exponent ((a,b),k) i,k)).val : ℝ) := by exact_mod_cast h0
  refine ⟨mul_nonneg hl' h0', ?_⟩
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_mul hu (h1.trans (Real.exp_le_exp.mpr hq)) h0' (hl'.trans hu)

private theorem tendsto_height (a b : QCode) (x : ℝ) (j : ℕ → ℕ)
    (hx : ∀ k, x ∈ cell a.val b.val k (j k)) :
    Tendsto (fun k => ((height ((a,b),k) (j k)).val : ℝ)) atTop
      (𝓝 (gaussianPDFReal 0 1 x)) := by
  obtain ⟨hl,hu⟩ := tendsto_edges _ _ _ hx
  have h : Tendsto (fun k => ((exponent ((a,b),k) (j k)).val : ℝ)) atTop (𝓝 (-x^2 / 2)) := by
    simp_rw [exponent_val]
    simpa only [max_self] using (((hl.pow 2).max (hu.pow 2)).neg.div_const 2)
  simpa only [height, QCode.val_mul, Rat.cast_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    using tendsto_gaussNormal.mul (tendsto_gaussExp h)

private def totalTo (p : Input) (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0,0,0)
    (fun i s => QCode.add s (height p i)) n

private theorem totalTo_comp : Computable₂ totalTo :=
  Computable₂.mk (Computable.nat_rec (h := fun p : Input × ℕ => fun s : ℕ × QCode =>
    QCode.add s.2 (height p.1 s.1)) Computable.snd (Computable.const (0,0,0))
    (QCode.add_comp.comp (Computable.snd.comp Computable.snd)
      (height_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))).to₂)

private def total (p : Input) : QCode := totalTo p (p.2+1)

private theorem total_comp : Computable total :=
  totalTo_comp.comp Computable.id (Computable.succ.comp Computable.snd)

private theorem total_val (p : Input) :
    ((total p).val : ℝ) = ∑ i ∈ Finset.range (p.2+1), ((height p i).val : ℝ) := by
  unfold total totalTo
  generalize p.2+1 = m
  induction m with
  | zero => simp [QCode.val]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (congrArg (fun q : ℚ => (q : ℝ)) (QCode.val_add _ _)).trans (Rat.cast_add _ _)

end GaussGrid

open GaussGrid

/-- Rational lower sum for the standard Gaussian probability of [a,b). -/
def gaussLower (p : (QCode × QCode) × ℕ) : QCode :=
  cond (decide (p.1.1.val < p.1.2.val)) (QCode.mul (binWidth p) (total p)) (0,0,0)

theorem gaussLower_comp : Computable gaussLower :=
  Computable.cond (QCode.lt_comp.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.comp Computable.fst)) (QCode.mul_comp.comp binWidth_comp total_comp)
    (Computable.const (0,0,0))

theorem gaussLower_spec (a b : QCode) :
    (∀ k : ℕ, 0 ≤ (gaussLower ((a,b),k)).val ∧
      ((gaussLower ((a,b),k)).val : ℝ) ≤ (gaussianReal 0 1).real (Ico (a.val : ℝ) (b.val : ℝ))) ∧
      Tendsto (fun k : ℕ => ((gaussLower ((a,b),k)).val : ℝ)) atTop
        (𝓝 ((gaussianReal 0 1).real (Ico (a.val : ℝ) (b.val : ℝ)))) := by
  by_cases hab : a.val < b.val
  · have hr : (a.val : ℝ) ≤ b.val := by exact_mod_cast hab.le
    have he (k : ℕ) : ((gaussLower ((a,b),k)).val : ℝ) = width a.val b.val k *
        ∑ i ∈ Finset.range (k+1), ((height ((a,b),k) i).val : ℝ) := by
      simp only [gaussLower, hab, decide_true, Bool.cond_true, QCode.val_mul, Rat.cast_mul,
        binWidth_val, total_val]
    obtain ⟨hb,ht⟩ := sum_bounds hr (fun k i => ((height ((a,b),k) i).val : ℝ))
      (height_bounds a b) (tendsto_height a b)
    refine ⟨fun k => ⟨?_, by rw [he]; exact (hb k).2⟩, ?_⟩
    · have h : 0 ≤ ((gaussLower ((a,b),k)).val : ℝ) := by rw [he]; exact (hb k).1
      exact_mod_cast h
    · simp_rw [he]
      exact ht
  · have hr : (b.val : ℝ) ≤ a.val := by exact_mod_cast le_of_not_gt hab
    have hz : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
    rw [Ico_eq_empty_of_le hr]
    simp [gaussLower, hab, hz]

end Networks.Enum
