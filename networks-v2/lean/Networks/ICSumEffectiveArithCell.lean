import Networks.ICSumEffectiveArithBox
import Networks.ICSumEffectiveArith
import Networks.ICSumTableBoxes
import Networks.ICSumTableLawRaw
import Networks.EnumGauss

/-! A rational lower estimate for one receiver's answer pattern. The
clipping radius and the precision of the Gaussian integrals are separate
inputs. First let the precision increase, then let the radius increase. -/

noncomputable section

namespace Networks.ICSum.Raw

open Letters.Channel MeasureTheory ProbabilityTheory Filter Capacity
open scoped Topology

variable {α : Type} [Primcodable α]

def cell (c : Raw) (n : ℕ) (bits : List Bool) (shift : ℕ → QCode) (t k : ℕ) : QCode :=
  qProd (n+1) fun i => Enum.gaussLower
    ((qLower n c.2.2.1 bits (shift i) t i, qUpper n c.2.2.1 bits (shift i) t i), k)

theorem cell_comp {c : α → Raw} {n : α → ℕ} {bits : α → List Bool}
    {shift : α → ℕ → QCode} {t k : α → ℕ}
    (hc : Computable c) (hn : Computable n) (hb : Computable bits) (hs : Computable₂ shift)
    (ht : Computable t) (hk : Computable k) :
    Computable fun a => (c a).cell (n a) (bits a) (shift a) (t a) (k a) := by
  have hl : Computable fun a => (c a).2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hc))
  exact qProd_comp (Computable.succ.comp hn) (Enum.gaussLower_comp.comp
    (((qLower_comp (hn.comp Computable.fst) (hl.comp Computable.fst) (hb.comp Computable.fst)
      hs (ht.comp Computable.fst) Computable.snd).pair
     (qUpper_comp (hn.comp Computable.fst) (hl.comp Computable.fst) (hb.comp Computable.fst)
      hs (ht.comp Computable.fst) Computable.snd)).pair (hk.comp Computable.fst))).to₂

/-- All estimates are valid for the unrestricted Gaussian law. At fixed
radius, they converge to the clipped cell mass. Those masses converge to
the unrestricted probability as the radius increases. -/
theorem cell_spec (c : Raw) (n : ℕ) (bits : List Bool) (shift : ℕ → QCode)
    (hlen : (c.tests n).length = bits.length) :
    (∀ t k, ((c.cell n bits shift t k).val : ℝ) ≤
      (stdGaussian (Space (n+1))).real {z | ((c.tests n).map fun p =>
        decide (((shift p.1.val).val : ℝ) + z p.1 < (p.2 : ℝ))) = bits}) ∧
    ∃ f : ℕ → ℝ,
      (∀ t, Tendsto (fun k => ((c.cell n bits shift t k).val : ℝ)) atTop (𝓝 (f t))) ∧
      Tendsto f atTop (𝓝 ((stdGaussian (Space (n+1))).real {z | ((c.tests n).map fun p =>
        decide (((shift p.1.val).val : ℝ) + z p.1 < (p.2 : ℝ))) = bits})) := by
  let f (t : ℕ) := (stdGaussian (Space (n+1))).real
    {z | (∀ i, -(t : ℝ) ≤ z i ∧ z i < t) ∧ ((c.tests n).map fun p =>
      decide (((shift p.1.val).val : ℝ) + z p.1 < (p.2 : ℝ))) = bits}
  let l (t : ℕ) (i : Fin (n+1)) := qLower n c.2.2.1 bits (shift i.val) t i.val
  let u (t : ℕ) (i : Fin (n+1)) := qUpper n c.2.2.1 bits (shift i.val) t i.val
  have hf (t : ℕ) : f t = ∏ i : Fin (n+1), (gaussianReal 0 1).real
      (Set.Ico ((l t i).val : ℝ) ((u t i).val : ℝ)) := by
    refine (mass_eq (c.tests n) bits (fun i => (shift i.val).val) t hlen).trans ?_
    apply Finset.prod_congr rfl
    intro i _
    unfold l u
    rw [qLower_val n c.2.2.1 bits (fun j => shift j.val) t i,
      qUpper_val n c.2.2.1 bits (fun j => shift j.val) t i]
    rfl
  refine ⟨?_, f, ?_, mass_tendsto (c.tests n) bits (fun i => (shift i.val).val)⟩
  · intro t k
    refine le_trans (b := f t) ?_ (measureReal_mono fun _ h => h.2)
    rw [cell, qProd_val, Rat.cast_prod, hf]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact Rat.cast_nonneg.mpr ((Enum.gaussLower_spec (l t i) (u t i)).1 k).1
    · exact ((Enum.gaussLower_spec (l t i) (u t i)).1 k).2
  · intro t
    simp only [cell, qProd_val, Rat.cast_prod, hf]
    exact tendsto_finsetProd _ fun i _ => (Enum.gaussLower_spec (l t i) (u t i)).2

end Networks.ICSum.Raw
