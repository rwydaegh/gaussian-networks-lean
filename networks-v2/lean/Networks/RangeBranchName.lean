import Networks.RangeLog
import Networks.RangeExact

/-! Effective evaluation of the dyadic branch used in grid queries. -/

namespace Networks.Range

abbrev GridQuery := ℕ × ℕ × Capacity.QCode

/-- Select a level at least `n` and reduce the numerator modulo that level's grid size. -/
def queryPair (n : ℕ) (p : GridQuery) : ℕ × ℕ :=
  (max n p.1, p.2.1 % 2 ^ (8 * max n p.1))

theorem queryPair_comp (n : ℕ) : Computable (queryPair n) := by
  have hlevel : Computable (fun p : GridQuery => max n p.1) :=
    Primrec.nat_max.to_comp.comp (Computable.const n) Computable.fst
  have hexp : Computable (fun p : GridQuery => 8 * max n p.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 8) hlevel
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsize : Computable (fun p : GridQuery => 2 ^ (8 * max n p.1)) :=
    hpow.to_comp.comp (Computable.const 2) hexp
  exact hlevel.pair (Primrec.nat_mod.to_comp.comp
    (Computable.fst.comp Computable.snd) hsize)

private theorem effective_branchRate :
    Effective (fun p : ℕ × ℕ => branchRate p.1 p.2) := by
  have hexp : Computable (fun p : ℕ × ℕ => 7 * p.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 7) Computable.fst
  have hhalf : QR (fun _ : ℕ × ℕ => (1 / 2 : ℝ)) :=
    (QR.const (α := ℕ × ℕ) (1 / 2)).congr (fun _ => by norm_num)
  have hone : QR (fun _ : ℕ × ℕ => (1 : ℝ)) :=
    (QR.const (α := ℕ × ℕ) 1).congr (fun _ => by norm_num)
  have hnum : QR (fun p : ℕ × ℕ => (p.2 : ℝ)) :=
    QR.natCast Computable.snd
  have harg := hone.add ((hnum.mul (hhalf.natPow hexp)).pow 2)
  have hlog := harg.log (fun p => by positivity)
  exact (hlog.mulQR hhalf).congr (fun p => by unfold branchRate; ring)

theorem effective_branch (n : ℕ) :
    Effective (fun p : GridQuery => branchRate (queryPair n p).1 (queryPair n p).2) :=
  effective_branchRate.comp (queryPair_comp n)

end Networks.Range
