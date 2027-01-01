import Networks.EnumSyntaxCodec
import Networks.ICSumEffectiveArith

/-!
Computing the total weight of a finite list of rectangles uses just bounded
sums and products. All three bounds may vary with the input, including
the number of receiving nodes. The scalar lower estimates may use any
convergent stream, with a common stage across all entries.
-/

noncomputable section
namespace Networks.Enum.Table

open Capacity Filter MeasureTheory ProbabilityTheory Networks.ICSum
open scoped Topology

/-- This convention agrees with division in the reals even on invalid syntax. -/
private def invNat (j : ℕ) : QCode :=
  cond (decide (j < 1)) (0,0,0) (1,0,j-1)

private theorem invNat_comp : Computable invNat :=
  Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const 1))
    (Computable.const (0,0,0))
    ((Computable.const 1).pair ((Computable.const 0).pair Computable.pred))

private theorem invNat_val (j : ℕ) : ((invNat j).val : ℝ) = (j : ℝ)⁻¹ := by
  cases j with
  | zero => norm_num [invNat, QCode.val]
  | succ j => simp [invNat, QCode.val, one_div]

abbrev IntervalStream := (QCode × QCode) × ℕ → QCode

/-- The factor 1/m is the uniform probability of the indicated message. -/
def rawLower (g : IntervalStream) (d : ℕ) (r : Table) (k : ℕ) : QCode :=
  QCode.mul
    (qSum r.N fun a => qProd d fun i => qProd r.n fun j =>
      g ((r.lo a i j, r.hi a i j), k))
    (invNat r.m)

theorem rawLower_comp {g : IntervalStream} (hg : Computable g) :
    Computable (fun p : ℕ × Table × ℕ => rawLower g p.1 p.2.1 p.2.2) := by
  unfold rawLower
  refine QCode.mul_comp.comp ?_ (invNat_comp.comp (m_comp.comp (Computable.fst.comp Computable.snd)))
  refine qSum_comp (N_comp.comp (Computable.fst.comp Computable.snd)) (Computable₂.mk ?_)
  refine qProd_comp (Computable.fst.comp Computable.fst) (Computable₂.mk ?_)
  refine qProd_comp (n_comp.comp (Computable.fst.comp (Computable.snd.comp
    (Computable.fst.comp Computable.fst)))) (Computable₂.mk ?_)
  let A := (((ℕ × Table × ℕ) × ℕ) × ℕ) × ℕ
  have he : Computable (fun p : A => (p.1.1.1.2.1, p.1.1.2, p.1.2, p.2)) :=
    (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
      (Computable.fst.comp Computable.fst)))).pair
    ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
  exact hg.comp (((lo_comp.comp he).pair (hi_comp.comp he)).pair
    (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp
      (Computable.fst.comp Computable.fst)))))

theorem rawLower_val (g : IntervalStream) (ι : Type) [Fintype ι] (r : Table) (k : ℕ) :
    ((rawLower g (Fintype.card (Option ι)) r k).val : ℝ) =
      (∑ a : Fin r.N, ∏ i : Option ι, ∏ j : Fin r.n,
        ((g ((r.lo a.val (node i) j.val, r.hi a.val (node i) j.val), k)).val : ℝ)) /
        (r.m : ℝ) := by
  rw [rawLower, QCode.val_mul, Rat.cast_mul, invNat_val, qSum_val, Rat.cast_sum, div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [qProd_val, Rat.cast_prod]
  exact ((Fintype.equivFin (Option ι)).prod_comp
    (fun i => ∏ j : Fin r.n,
      ((g ((r.lo a.val i.val j.val, r.hi a.val i.val j.val), k)).val : ℝ))).symm

end Networks.Enum.Table

