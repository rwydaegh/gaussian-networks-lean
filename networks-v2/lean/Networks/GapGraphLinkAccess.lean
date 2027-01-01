import Networks.GapGraphLinkFamily
import Networks.GapAugEncodeAccess
import Networks.PackingEffectiveBase

/-! Translate natural adjacency queries from the encoder to the packing graph. -/

namespace Networks.GapGraphLink

open GapCore

variable {n : ℕ → ℕ} {k : ℕ}
  {E : ∀ e, EdgeSet (Fin (n e) × Option (Fin (k + 1))) (Fin (k + 1))}

private theorem optionIndex_val (i : Option (Fin (k + 1))) :
    (optionIndex (k + 1) i).val = Packing.idx i := by
  cases i <;> rfl

/-- Computing adjacency of the numbered graph only needs the original
adjacency algorithm and division with remainder by the clique labels per question. -/
def graphAccess (A : Packing.GraphAccess E) :
    GapAugEncode.GraphAccess (count (k + 1) n) (edges E) where
  edge p := A.adj (p.1, p.2.1 / (k + 1 + 1), p.2.1 % (k + 1 + 1), p.2.2.1,
    p.2.2.2.1 / (k + 1 + 1), p.2.2.2.1 % (k + 1 + 1), p.2.2.2.2)
  effective := by
    let W := ℕ × ℕ × ℕ × ℕ × ℕ
    have e : Computable (fun p : W => p.1) := Computable.fst
    have i : Computable (fun p : W => p.2.1) := Computable.fst.comp Computable.snd
    have a : Computable (fun p : W => p.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have j : Computable (fun p : W => p.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have b : Computable (fun p : W => p.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have w : Computable (fun _ : W => k + 1 + 1) := Computable.const _
    exact A.adj_comp.comp (e.pair ((Primrec.nat_div.to_comp.comp i w).pair
      ((Primrec.nat_mod.to_comp.comp i w).pair (a.pair
        ((Primrec.nat_div.to_comp.comp j w).pair ((Primrec.nat_mod.to_comp.comp j w).pair b))))))
  correct e v w := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.decide_iff, edges, mem_relabelEdges]
    rw [← cliqueIndex_symm_question v.1, ← cliqueIndex_symm_label v.1,
      ← cliqueIndex_symm_question w.1, ← cliqueIndex_symm_label w.1,
      optionIndex_val, optionIndex_val]
    exact A.adj_iff e _ _ v.2 _ _ w.2

end Networks.GapGraphLink
