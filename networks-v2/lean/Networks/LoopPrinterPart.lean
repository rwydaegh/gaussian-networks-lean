import Networks.MatrixCompileTape
import Networks.LoopPrinterBind
import Networks.LoopPrinterInit

/-! Composition of finite register banks. The initialization pass computes each
register from the level counter before emitting any rows. -/

namespace Networks.LoopPrinter.Seed

open MatrixCompile MatrixCompile.Command SeedArith
open MatrixProgram (Op)
open SeedExprCompile (PolynomialBound)

noncomputable section

/-- A component has a finite register bank, an initializer for each counter and
a time bound. Its row command leaves the initialized bank unchanged. -/
structure Component (ι : Type) where
  Reg : Type
  finite : Fintype Reg
  dec : DecidableEq Reg
  initial : ℕ → Reg → ℕ
  compute : ∀ i, Rep (fun n : ℕ => fun _ : Unit => n) (fun n => initial n i)
  code : ∀ {κ : Type}, (Reg ↪ κ) → Command κ ι
  output : ℕ → List (SignedRow ι)
  cost : ℕ → ℕ
  poly : PolynomialBound cost
  run : ∀ {κ : Type} [DecidableEq κ] (R : Reg ↪ κ) (v : Values κ) (n : ℕ),
    (∀ i, v (R i) = initial n i) →
    ∃ xs, Exec (code R) v xs v ∧ xs.filter Op.active = rowCodes (output n) ∧ xs.length ≤ cost n

attribute [instance] Component.finite Component.dec

namespace Component

variable {ι κ α β : Type}

private def left (R : α ⊕ β ↪ κ) : α ↪ κ :=
  ⟨fun i => R (.inl i), fun _ _ h => Sum.inl.inj (R.injective h)⟩

private def right (R : α ⊕ β ↪ κ) : β ↪ κ :=
  ⟨fun i => R (.inr i), fun _ _ h => Sum.inr.inj (R.injective h)⟩

/-- Concatenation uses disjoint register banks and preserves the row order. -/
def append (A B : Component ι) : Component ι where
  Reg := A.Reg ⊕ B.Reg
  finite := inferInstanceAs (Fintype (A.Reg ⊕ B.Reg))
  dec := inferInstanceAs (DecidableEq (A.Reg ⊕ B.Reg))
  initial n := Sum.elim (A.initial n) (B.initial n)
  compute i := by
    cases i with
    | inl a => exact A.compute a
    | inr b => exact B.compute b
  code R := .seq (A.code (left R)) (B.code (right R))
  output n := A.output n ++ B.output n
  cost n := A.cost n + B.cost n
  poly := A.poly.add B.poly
  run R v n hv := by
    obtain ⟨xs, he, ht, hc⟩ := A.run (left R) v n (fun i => hv (.inl i))
    obtain ⟨ys, he', ht', hc'⟩ := B.run (right R) v n (fun i => hv (.inr i))
    refine ⟨xs ++ ys, he.seq he', ?_, ?_⟩
    · rw [List.filter_append, ht, ht']
      simp only [rowCodes, List.flatMap_append]
    · rw [List.length_append]
      exact Nat.add_le_add hc hc'

variable (A : Component ι)

def initializer (i : A.Reg) : Expr Unit := (A.compute i).choose

abbrev Register := A.Reg ⊕ Fin (workSize A.initializer)

def program (R : A.Register ↪ κ) (level : κ) : Command κ ι :=
  bind A.initializer (fun _ => level) (left R) (right R) (A.code (left R))

def budget (n : ℕ) := bindTime A.initializer n + A.cost n

theorem budget_polynomial : PolynomialBound A.budget :=
  PolynomialBound.add (bindTime_polynomial A.initializer) A.poly

/-- Starting with the level alone, initialize the entire bank, run the row commands,
then clear all temporaries. -/
theorem exec_program [DecidableEq κ] (R : A.Register ↪ κ) (level : κ)
    (v : Values κ) (n : ℕ) (hlevel : v level = n) (hv : ∀ i, v (R i) = 0)
    (hd : ∀ i, level ≠ R i) :
    ∃ xs, Exec (A.program R level) v xs v ∧ xs.filter Op.active = rowCodes (A.output n) ∧
      xs.length ≤ A.budget n := by
  refine exec_bind A.initializer (fun _ => level) (left R) (right R) (A.code (left R)) v n
    (A.cost n) _ (left R).injective (right R).injective
    (fun _ j => hd (.inl j)) (fun _ j => hd (.inr j)) ?_
    (fun i => hv (.inl i)) (fun i => hv (.inr i)) (fun _ => hlevel.le) ?_
  · intro i j h
    cases R.injective (show R (.inl i) = R (.inr j) from h)
  · intro w hw _
    refine A.run (left R) w n fun i => ?_
    rw [hw, show (v ∘ fun _ : Unit => level) = fun _ => n from funext (fun _ => hlevel)]
    exact (A.compute i).choose_spec n

end Component
end

end Networks.LoopPrinter.Seed

#print axioms Networks.LoopPrinter.Seed.Component.append
#print axioms Networks.LoopPrinter.Seed.Component.exec_program
