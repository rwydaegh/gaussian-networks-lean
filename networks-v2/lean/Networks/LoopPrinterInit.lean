import Networks.SeedPlan
import Networks.SeedArithWire
import Networks.SeedExprCompileBounds

/-! Initial sizes for the seed printer, computed from one input register. -/

namespace Networks.LoopPrinter.Seed

open Networks.Seed (Plan)
open Networks.SeedArith (Rep)
open Networks.SeedExprCompile

/-- Number of external pins at level `n`. -/
def width (d k n : ℕ) : ℕ := d * (k * (n + 1))

variable (d k : ℕ) (P : Plan)

theorem width_rep : Rep (fun n : ℕ => fun _ : Unit => n) (width d k) :=
  (Rep.lit d).mul ((Rep.lit k).mul ((Rep.var ()).add (Rep.lit 1)))

theorem time_rep : Rep (fun n : ℕ => fun _ : Unit => n) (fun n => P.time (width d k n)) :=
  SeedArithWire.timeBound_rep P.c P.d (width_rep d k)

theorem wires_rep : Rep (fun n : ℕ => fun _ : Unit => n)
    (fun n => (P.program (width d k n)).n) :=
  SeedArithWire.wireCount_rep (P.k + 1) P.State (width_rep d k) (time_rep d k P)

theorem vars_rep : Rep (fun n : ℕ => fun _ : Unit => n) (fun n => P.vars (width d k n)) :=
  (Rep.lit P.B).mul (((width_rep d k).add (Rep.lit 1)).pow P.D)

theorem count_rep : Rep (fun n : ℕ => fun _ : Unit => n)
    (fun n => 2 * P.vars (width d k n) ^ 3) :=
  (Rep.lit 2).mul ((vars_rep d k P).pow 3)

theorem slots_rep : Rep (fun n : ℕ => fun _ : Unit => n)
    (fun n => (P.tests (width d k n)).L) :=
  (((width_rep d k).add (wires_rep d k P)).add (vars_rep d k P)).add (Rep.lit 1)

/-- The expression evaluator bounds every size computed from the level. -/
theorem poly_of_rep {f : ℕ → ℕ} (h : Rep (fun n : ℕ => fun _ : Unit => n) f) :
    PolynomialBound f := by
  obtain ⟨e, he⟩ := h
  exact (valueBound_polynomial e).of_le fun n =>
    (he n).symm.trans_le (eval_le_valueBound e _ n (fun _ => le_rfl))

/-- A polynomial tick budget remains polynomial after substituting a computed size. -/
theorem poly_comp {f g : ℕ → ℕ} (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f (g n)) := by
  obtain ⟨C, p, hp⟩ := hf
  have hpow (i : ℕ) : PolynomialBound (fun n => (g n + 1) ^ i) := by
    induction i with
    | zero => simpa only [pow_zero] using PolynomialBound.const 1
    | succ i ih => simpa only [pow_succ] using ih.mul (hg.add (PolynomialBound.const 1))
  exact ((PolynomialBound.const C).mul (hpow p)).of_le fun n => hp (g n)

end Networks.LoopPrinter.Seed

#print axioms Networks.LoopPrinter.Seed.slots_rep
#print axioms Networks.LoopPrinter.Seed.poly_of_rep
#print axioms Networks.LoopPrinter.Seed.poly_comp
