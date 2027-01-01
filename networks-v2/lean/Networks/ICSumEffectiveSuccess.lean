import Networks.ICSumEffectiveCode
import Networks.ICSumEffectiveLimits
import Networks.ICSumEffectiveArithCell
import Networks.ICSumTableBoxesPartition

/-! Effective lower bounds for the conditional success of one receiver. -/

noncomputable section
namespace Networks.ICSum.Raw

open Letters.Channel MeasureTheory ProbabilityTheory Capacity

variable {α : Type} [Primcodable α]

/-- At each input word, add all clipped comparison traces which the decoder
maps to the intended message. -/
def successLower (c : Raw) (n r : ℕ) (shift : ℕ → QCode) (t k : ℕ) : QCode :=
  qSumBits (c.tests n).length fun bits =>
    cond (decide (c.read bits = r)) (c.cell n bits shift t k) (0,0,0)

theorem successLower_comp {c : α → Raw} {n r : α → ℕ} {shift : α → ℕ → QCode}
    {t k : α → ℕ} (hc : Computable c) (hn : Computable n) (hr : Computable r)
    (hs : Computable₂ shift) (ht : Computable t) (hk : Computable k) :
    Computable fun a => (c a).successLower (n a) (r a) (shift a) (t a) (k a) := by
  have hl : Computable (fun a => ((c a).tests (n a)).length) := by
    simp only [tests, List.length_map]
    exact Computable.list_length.comp (Computable.fst.comp (Computable.snd.comp
      (Computable.snd.comp hc)))
  refine qSumBits_comp hl ?_
  apply Computable₂.mk
  exact Computable.cond (Primrec.eq.decide.to_comp.comp
    (read_comp.comp (hc.comp Computable.fst) Computable.snd) (hr.comp Computable.fst))
    (cell_comp (hc.comp Computable.fst) (hn.comp Computable.fst) Computable.snd
      (hs.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
      (ht.comp Computable.fst) (hk.comp Computable.fst)) (Computable.const _)

/-- The finite answer strings form an exact partition, even if a decoder
tests a coordinate more than once. -/
theorem successLower_spec (c : Raw) (n : ℕ) (r : Fin (c.1+1)) (shift : ℕ → QCode)
    (y : Space (n+1)) (hy : ∀ i, ((shift i.val).val : ℝ) = y i) :
    Below (fun t k => ((c.successLower n r.val shift t k).val : ℝ))
      ((stdGaussian (Space (n+1))).real {z | (c.user n).decode (y + z) = r}) := by
  have he : {z | (c.user n).decode (y + z) = r} =
      {z : Space (n+1) | c.read ((c.tests n).map fun p =>
        decide (((shift p.1.val).val : ℝ) + z p.1 < (p.2 : ℝ))) = r.val} := by
    ext z
    simp only [Set.mem_ofPred_eq, hy]
    exact Fin.ext_iff
  rw [he, mass_partition (c.tests n) (fun i => (shift i.val).val) c.read r.val]
  simp only [successLower, qSumBits_val, Rat.cast_sum]
  apply Below.sum
  intro bits
  by_cases hb : c.read (List.ofFn bits) = r.val
  · simp only [hb, decide_true, Bool.cond_true, ite_true]
    exact cell_spec c n _ shift (by simp)
  · have hz : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
    simp only [hb, decide_false, Bool.cond_false, ite_false, hz, Rat.cast_zero]
    exact Below.zero

end Networks.ICSum.Raw
