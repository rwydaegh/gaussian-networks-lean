import Networks.MatrixAssembly
import Networks.MatrixGlobalDomain

/-! Block diagonal local assignments for the global controller syntax. -/

namespace Networks.MatrixAssembly.Global

open Dove Matrix MatrixGlobal MatrixProgram
open scoped Matrix
noncomputable section

/-- The Dove domain on a finite real coordinate space. -/
def KindValid {A : Type*} [Fintype A] [DecidableEq A] (k : Kind)
    (X : Matrix A A ℝ) : Prop :=
  match k with
  | .proj => Capacity.Edge.IsProjection X
  | .contr => (1 - Xᵀ * X).PosSemidef
  | .symm => Xᵀ = X ∧ (1 - Xᵀ * X).PosSemidef

theorem kindValid_fin {D : ℕ} (k : Kind) (A : Mat D) :
    KindValid k A ↔ k.Valid A := by cases k <;> rfl

variable {I : Type*} {K : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {D : ℕ} {Q ι κ : Type}

variable (e : (Σ i, K i) ≃ Fin D)
  (root seed : Mat D) (branches : Fin 2 → Mat D)
  (L : ∀ i, Fixed.Var Q ι κ → Matrix (K i) (K i) ℝ)

/-- The clock geometry gives the first three variables. The others are assembled level by level. -/
def assignment : MatrixGlobal.Assignment D Q ι κ
  | .root => root
  | .seed => seed
  | .branch s => branches s
  | .local v => assemble e (fun i => L i v)

/-- The local interpreter squares positive coordinates and derives the increment from the clock. -/
def localValue (period : ℕ) (a : I → ℝ) (i : I) :
    Fixed.Var Q ι κ → Matrix (K i) (K i) ℝ
  | .inc => (period : ℝ)⁻¹ • (a i • 1)
  | .K => (L i .K)ᵀ * L i .K
  | .C c => (L i (.C c))ᵀ * L i (.C c)
  | .B c => (L i (.B c))ᵀ * L i (.B c)
  | v => L i v

private theorem gram_local (v : Fixed.Var Q ι κ) :
    ((assignment e root seed branches L) (.local v))ᵀ *
        (assignment e root seed branches L) (.local v) =
      assemble e (fun i => (L i v)ᵀ * L i v) := by
  change (assemble e (fun i => L i v))ᵀ * assemble e (fun i => L i v) = _
  rw [assemble_transpose, ← map_mul]
  rfl

/-- The global interpreter evaluates the local variables blockwise. -/
theorem local_eval (period : ℕ) (a : I → ℝ)
    (hclock : clock.eval (assignment e root seed branches L) =
      assemble e (fun i => a i • 1)) :
    localAssignment period (assignment e root seed branches L) =
      fun v => assemble e (fun i => localValue L period a i v) := by
  funext v
  cases v with
  | inc =>
    rw [localAssignment_inc, hclock, ← map_smul]
    rfl
  | K => exact gram_local e root seed branches L .K
  | C c => exact gram_local e root seed branches L (.C c)
  | B c => exact gram_local e root seed branches L (.B c)
  | U | H | Z | Y | P _ | F _ | X _ => rfl

/-- The scalar level clock commutes with every local coordinate. -/
theorem locality_exact (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ) (a : I → ℝ)
    (hclock : clock.eval (assignment e root seed branches L) =
      assemble e (fun i => a i • 1)) (v : Fixed.Var Q ι κ) :
    (MatrixGlobal.residual p types period (.locality v)).eval
      (assignment e root seed branches L) = 0 := by
  rw [eval_locality, local_eval e root seed branches L period a hclock, hclock,
    assemble_smul_one]
  exact sub_eq_zero.mpr (commute_level e a (fun i => localValue L period a i v)).eq

/-- A unitary matrix on each level gives an exact global Gram equation. -/
theorem gram_exact (v : Fixed.Var Q ι κ)
    (h : ∀ i, (L i v)ᵀ * L i v = 1) :
    ((assignment e root seed branches L) (.local v))ᵀ *
      (assignment e root seed branches L) (.local v) = 1 := by
  rw [gram_local, show (fun i => (L i v)ᵀ * L i v) = 1 from funext h, map_one]

theorem controllerUnitary_exact (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ)
    (hU : ∀ i, (L i .U)ᵀ * L i .U = 1) :
    (MatrixGlobal.residual p types period .controllerUnitary).eval
      (assignment e root seed branches L) = 0 := by
  simp only [MatrixGlobal.residual, eval_exprSub, eval_exprSquare, Expr.eval,
    Rat.cast_one, one_smul, gram_exact e root seed branches L .U hU, sub_self]

theorem letterUnitary_exact (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ) (l : ι)
    (hX : types l = .unitary → ∀ i, (L i (.X l))ᵀ * L i (.X l) = 1) :
    (MatrixGlobal.residual p types period (.letterUnitary l)).eval
      (assignment e root seed branches L) = 0 := by
  by_cases h : types l = .unitary
  · simp only [MatrixGlobal.residual, h, ite_true, eval_exprSub, eval_exprSquare, Expr.eval,
      Rat.cast_one, one_smul, gram_exact e root seed branches L (.X l) (hX h), sub_self]
  · simp only [MatrixGlobal.residual, h, ite_false, Expr.eval, Rat.cast_zero, zero_smul]

/-- Every controller equation vanishes globally when it vanishes on each materialized level. -/
theorem controller_exact (p : Fixed Q ι κ) (types : ι → LetterKind) (period : ℕ) (a : I → ℝ)
    (hclock : clock.eval (assignment e root seed branches L) =
      assemble e (fun i => a i • 1)) (r : Fixed.Row Q ι κ)
    (h : ∀ i, eval (localValue L period a i) (p.residual r) = 0) :
    (MatrixGlobal.residual p types period (.controller r)).eval
      (assignment e root seed branches L) = 0 := by
  rw [eval_controller, local_eval e root seed branches L period a hclock, eval_assemble_fin,
    show (fun i => eval (localValue L period a i) (p.residual r)) = 0 from funext h, map_zero]

private theorem kindValid_assemble (k : Kind) (A : ∀ i, Matrix (K i) (K i) ℝ)
    (h : ∀ i, KindValid k (A i)) : k.Valid (assemble e A) := by
  cases k with
  | proj => exact assemble_projection e A h
  | contr => exact assemble_contraction e A h
  | symm =>
    exact ⟨(assemble_transpose e A).trans (congrArg (assemble e) (funext fun i => (h i).1)),
      assemble_contraction e A (fun i => (h i).2)⟩

/-- The raw syntax domain follows from the spatial certificates and the local raw domains. -/
theorem valid (types : ι → LetterKind)
    (hr : Capacity.Edge.IsProjection root) (hs : (1 - seedᵀ * seed).PosSemidef)
    (hb : ∀ s, (branches s)ᵀ * branches s = 1)
    (hL : ∀ i v, KindValid (rawKind types (.local v)) (L i v)) :
    ∀ v, (rawKind types v).Valid ((assignment e root seed branches L) v)
  | .root => hr
  | .seed => hs
  | .branch s => by
    change (1 - (branches s)ᵀ * branches s).PosSemidef
    rw [hb s, sub_self]
    exact PosSemidef.zero
  | .local v => kindValid_assemble e _ _ fun i => hL i v

#print axioms locality_exact
#print axioms controller_exact
#print axioms valid

end

end Networks.MatrixAssembly.Global
