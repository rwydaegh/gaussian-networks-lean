import Networks.DoveCompress
import Networks.DoveDecode
import Networks.DoveRestore
import Networks.DoveTransfer

/-! Reconstruction in the actual first corner. The equations imposed on
the quotient are affine rows, triangle rows and the two reward inclusions.
No rounded matrices or small residual estimates occur in the input. -/

namespace Networks.Dove

noncomputable section
open Capacity.Edge

variable {V J I : Type} {n : I → ℕ} {S : System V J} {ε : I → ℝ} {hε : ∀ i, 0 ≤ ε i}
variable {B : BoundedFamily n}

section Algebra

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℚ R] {e f g : R}

theorem Words.compress_row (W : Words (Word V) e f g) (a : Affine V) :
    e * Affine.algebraEval (fun w => (W.p12 w).T) a * f * W.J₂ =
      Affine.algebraEval W.U a := by
  induction a with
  | nil => simp [Affine.algebraEval]
  | cons t a ih =>
    obtain ⟨q,w⟩ := t
    rw [Affine.algebraEval, Affine.algebraEval, mul_add, add_mul, add_mul, ih]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Words.U, Pair.X]

theorem Affine.map_algebraEval {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A]
    (φ : A →⋆ₙₐ[ℚ] R) (Y : Word V → A) (a : Affine V) :
    φ (Affine.algebraEval Y a) = Affine.algebraEval (fun w => φ (Y w)) a := by
  induction a with
  | nil => simp [Affine.algebraEval]
  | cons t a ih =>
    obtain ⟨q,w⟩ := t
    simp only [Affine.algebraEval, map_add, map_smul, ih]

end Algebra

variable [Fintype V] [Fintype J] [DecidableEq V]

/-- A total word table can reuse the empty word outside the finite list.
Only the prescribed finite triples and the affine rows are inspected. -/
structure TestedWords (S : System V J) (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (B : BoundedFamily n) where
  E : BoundedFamily n
  first : ∀ i, IsProjection (E.atIndex i)
  f : ErrorQuotient n ε hε
  g : ErrorQuotient n ε hε
  W : Words (Word V) (quotientMap ε hε E) f g
  empty : W.identity = []
  triangle : ∀ t ∈ S.triples,
    Nonempty (ProductRow (W.p12 t.1) (W.p23 t.2.1) (W.p13 t.2.2))
  affine : ∀ j, Affine.algebraEval (fun w => (W.p12 w).T) ((S.residual j).expand S.kind) = 0
  incl₁ : (W.p12 W.identity).P * quotientMap ε hε B = quotientMap ε hε B
  incl₂ : (W.p12 [Letter.pos S.reward false]).P * quotientMap ε hε B = quotientMap ε hε B

namespace TestedWords

variable (T : TestedWords S ε hε B)

def coord (i : I) := Classical.choice (GraphCorner.coordinates _ (T.first i))

abbrev dim (i : I) := (T.coord i).dim

abbrev φ := extendQuotient T.coord ε hε

theorem φ_one : T.φ 1 = quotientMap ε hε T.E :=
  extendQuotient_one T.coord ε hε

theorem φ_injective : Function.Injective T.φ :=
  extendQuotient_injective T.coord ε hε

theorem smaller_words :
    ∃ Y : Word V → ErrorQuotient T.dim ε hε,
      (∀ w, T.φ (Y w) = T.W.U w) ∧ Y [] = 1 ∧
      (∀ w, star (Y w) * Y w = 1) ∧
      (∀ t ∈ S.triples, Y t.1 * Y t.2.1 = Y t.2.2) ∧
      (∀ j, Affine.algebraEval Y ((S.residual j).expand S.kind) = 0) := by
  have hex (w : Word V) : ∃ y : ErrorQuotient T.dim ε hε, T.φ y = T.W.U w := by
    refine exists_preimage_of_supported T.coord ε hε _ ?_ ?_
    · change T.φ 1 * T.W.U w = _
      rw [T.φ_one, T.W.left_U]
    · change T.W.U w * T.φ 1 = _
      rw [T.φ_one, T.W.right_U]
  choose Y hY using hex
  refine ⟨Y, hY, T.φ_injective ?_, fun w => T.φ_injective ?_,
    fun t ht => T.φ_injective ?_, fun j => T.φ_injective ?_⟩
  · rw [hY, T.φ_one, ← T.empty, T.W.U_one]
  · rw [map_mul, map_star, hY, T.φ_one, T.W.star_U_mul]
  · rw [map_mul, hY, hY, hY]
    exact T.W.U_mul (Classical.choice (T.triangle t ht))
  · rw [Affine.map_algebraEval, map_zero]
    simp only [hY]
    rw [← T.W.compress_row, T.affine, mul_zero, zero_mul, zero_mul]

/-- Lift the orthogonal letters jointly, imposing involutivity only for the
first generator of a projection variable. All residuals are consequently
zero classes for the original Frobenius scale. -/
theorem restored :
    ∃ U : V → Bool → BoundedFamily T.dim,
      (∀ i, S.Valid (fun v => (decodedFamily S.kind U v).atIndex i)) ∧
      (∀ j, quotientMap ε hε ((S.residual j).familyEval (decodedFamily S.kind U)) = 0) ∧
      2 * quotientMap ε hε (extendFamily T.coord (decodedFamily S.kind U S.reward)) =
        quotientMap ε hε T.E + T.W.U [Letter.pos S.reward false] := by
  obtain ⟨Y, hY, h₁, hstar, hprod, hrow⟩ := T.smaller_words
  have inv (v : V) (b : Bool) (hp : S.kind v = .proj ∧ b = false) :
      Y [Letter.pos v b] * Y [Letter.pos v b] = 1 := by
    rcases hp with ⟨hp, rfl⟩
    exact (hprod _ (S.involution_triple v hp)).trans h₁
  choose U hu ho hi using fun v b => restore_orthogonal ε hε
    (Y [Letter.pos v b]) (hstar _) (S.kind v = .proj ∧ b = false) (inv v b)
  have hword := S.quotient_word_eq_starEval Y (fun v b => quotientMap ε hε (U v b))
    h₁ (fun v b => (hu v b).symm) (by intro v b; rw [hu, hstar]) hprod
  refine ⟨U, ?_, fun j => S.quotientMap_residual_eq_zero ε hε U Y hword j (hrow j), ?_⟩
  · intro i
    simp only [decodedFamily_atIndex]
    exact S.valid_decode (fun v b => ho v b i) (fun v hp => hi v false ⟨hp, rfl⟩ i)
  · have h := congrArg T.φ (S.quotientMap_decode_reward ε hε U)
    rw [two_mul, map_add, map_add, T.φ_one, hu, hY, ← two_mul] at h
    exact h

include T in
theorem reconstruct : Nonempty (Reconstruction S ε hε B (Word V)) := by
  obtain ⟨U, hvalid, hzero, hsign⟩ := T.restored
  let X := decodedFamily S.kind U
  exact ⟨{
    E := T.E
    first := T.first
    f := T.f
    g := T.g
    words := T.W
    r := [Letter.pos S.reward false]
    incl₁ := T.incl₁
    incl₂ := T.incl₂
    d := T.dim
    dim := fun i => (T.coord i).trace_range
    X := fun i v => (X v).atIndex i
    valid := hvalid
    residual := fun j => (S.residual j).familyEval X
    eval := fun j i => Expr.familyEval_atIndex X (S.residual j) i
    zero := hzero
    R := extendFamily T.coord (X S.reward)
    proj := fun i => (T.coord i).extend_projection (S.reward_projection (hvalid i))
    trace := extendFamily_trace T.coord (X S.reward)
    sign := hsign
  }⟩

end TestedWords

open Graph

/-- Uniform soundness given only the three-corner tests in the quotient of
all assignments. This step includes restoration of the matrices and the
quadratic comparison of ranks. -/
theorem sound_of_testedWords {Q O : Type} [Fintype Q] [Fintype O]
    (G : QuestionTest Q O) {v : ℝ} (hv : 0 ≤ v) (hs : S.Stable v)
    (T : TestedWords S (AllScale G) (AllScale.nonneg G) (AllRep G)) :
    ∃ K : ℝ, 0 ≤ K ∧ G.Sound (v/3) K :=
  sound_of_reconstruction G hv hs (Classical.choice T.reconstruct)

#print axioms sound_of_testedWords

end
end Networks.Dove
