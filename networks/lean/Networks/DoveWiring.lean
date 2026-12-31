import Networks.DoveJoint
import Networks.DoveMagic
import Networks.DoveLinear

/-! A certificate that a finite graph test imposes a signed affine row. -/

namespace Networks.Dove.Contexts

open Networks.Graph Expansion.Projection
open scoped BigOperators

noncomputable section

variable {V C O : Type} [Fintype V] [Fintype C] [Fintype O]
variable {D : Contexts V C O}
variable {I : Type} {n : I → ℕ} (F : ∀ i, Occ V O → Assignment (Fin (n i)))

/-- The selected coordinates and comparisons of one simultaneous question. -/
structure BooleanWiring {A : Type} (coord : A → V) where
  question : C
  bit : ↥(D.fibre question) → A → Bool
  opposite : ∀ o i, D.inconsistent (coord i) (!(bit o i)) o.val

/-- Select the first coordinate at `false` and the second at `true`. -/
def pairCoords (x y : V) : Bool → V := fun b => if b then y else x

namespace BooleanWiring

variable {A : Type} {coord : A → V} (W : BooleanWiring (D := D) coord)

def joint : JointContext (D.QuotientRing F) ↥(D.fibre W.question) A :=
  D.quotientJoint F W.question coord W.bit W.opposite

include W

theorem signs_commute (a b : A) :
    Commute (D.quotientSign F (coord a)) (D.quotientSign F (coord b)) :=
  D.quotientSign_commute F W.question coord W.bit W.opposite a b

theorem sign_commutes (a b : A) :
    Commute (D.quotientSign F (coord a)) (D.quotientPositive F (coord b)) :=
  D.quotientSign_commute_positive F W.question coord W.bit W.opposite a b

theorem projections_commute (a b : A) :
    Commute (D.quotientPositive F (coord a)) (D.quotientPositive F (coord b)) :=
  (W.joint F).commute a b

end BooleanWiring

/-- The six prescribed parity questions for one pair of anticommuting signs. -/
structure MagicWiring (x z : V) where
  entry : Fin 3 → Fin 3 → V
  xpos : entry 0 1 = x
  zpos : entry 1 0 = z
  rows : ∀ i, BooleanWiring (D := D) (entry i)
  cols : ∀ j, BooleanWiring (D := D) (fun i => entry i j)
  rowParity : ∀ i o, ([0, 1, 2] : List (Fin 3)).foldr
    (fun j b => Bool.xor (!((rows i).bit o j)) b) false = false
  colParity : ∀ j o, ([0, 1, 2] : List (Fin 3)).foldr
    (fun i b => Bool.xor (!((cols j).bit o i)) b) false = decide (j = 2)

namespace MagicWiring

variable {x z : V} (W : MagicWiring (D := D) x z)

def quotient : MagicSquare (D.QuotientRing F) where
  entry i j := D.quotientSign F (W.entry i j)
  square i j := D.quotientSign_mul_self F (W.entry i j)
  rowComm i j k := (W.rows i).signs_commute F j k
  colComm i j k := (W.cols k).signs_commute F i j
  rowProduct i := by
    have h := (W.rows i).joint F |>.sign_product_eq [0, 1, 2] false (W.rowParity i)
    simpa [BooleanWiring.joint, quotientJoint, JointContext.binarySign, mul_assoc, signed]
      using h
  colProduct j := by
    have h := (W.cols j).joint F |>.sign_product_eq [0, 1, 2] (decide (j = 2)) (W.colParity j)
    by_cases hj : j = 2 <;>
      simpa [BooleanWiring.joint, quotientJoint, JointContext.binarySign, mul_assoc, signed, hj]
        using h

include W

theorem anticommute :
    D.quotientSign F x * D.quotientSign F z =
      -(D.quotientSign F z * D.quotientSign F x) := by
  simpa [quotient, W.xpos, W.zpos] using (W.quotient F).anticommute

end MagicWiring

/-- A binary indicator compared with every outcome represents the indicated outcome. -/
theorem quotient_indicator (c : C) {k : ℕ} (labels : Bits k ≃ ↥(D.fibre c))
    (v : V) (s : Bits k)
    (hbad : ∀ t, D.inconsistent v (!(decide (t = s))) (labels t).val) :
    D.quotientPositive F v = (D.quotientSigned F c labels).outcome s := by
  let Q := D.quotientSigned F c labels
  calc
    D.quotientPositive F v = D.quotientPositive F v * ∑ t, Q.outcome t := by
      rw [Q.sum_outcome, mul_one]
    _ = Q.outcome s * ∑ t, Q.outcome t := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have h := D.read_bit F v (labels t).val (decide (t = s)) (hbad t)
      change D.quotientPositive F v * Q.outcome t =
        if decide (t = s) then Q.outcome t else 0 at h
      by_cases hs : t = s
      · subst t
        simpa [Q.outcome_sq] using h
      · rw [Q.outcome_mul]
        simpa [hs, Ne.symm hs] using h
    _ = _ := by rw [Q.sum_outcome, mul_one]

/-- Every equation needed for signed-row readout is supplied by named graph questions
or forbidden pairs. The certificate is independent of the matrix assignments. -/
structure SignedWiring (k : ℕ) where
  distinguished : Fin k
  x : Fin k → V
  z : Fin k → V
  xquestion : C
  zquestion : C
  xlabels : Bits k ≃ ↥(D.fibre xquestion)
  zlabels : Bits k ≃ ↥(D.fibre zquestion)
  xbits : ∀ s i, D.inconsistent (x i) (s i) (xlabels s).val
  zbits : ∀ s i, D.inconsistent (z i) (s i) (zlabels s).val
  square : ∀ i, MagicWiring (D := D) (x i) (z i)
  cross : ∀ i j, i ≠ j → BooleanWiring (D := D) (pairCoords (x i) (z j))
  term : Bits k → V
  xterm : ∀ i u, BooleanWiring (D := D) (pairCoords (x i) (term u))
  zterm : ∀ i u, BooleanWiring (D := D) (pairCoords (z i) (term u))
  e : Bits k → V
  product : Bits k → V
  ebits : ∀ s t, D.inconsistent (e s) (!(decide (t = s))) (zlabels t).val
  multiply : ∀ u, BooleanWiring (D := D) (![e u, term u, product u] : Fin 3 → V)
  multiplyBits : ∀ u o, (multiply u).bit o 2 = ((multiply u).bit o 0 && (multiply u).bit o 1)
  diagonal : V
  union : BooleanWiring (D := D) (fun i : Option (Bits k) => i.elim diagonal product)
  unionBits : ∀ o, (∑ u, if union.bit o (some u) then (1 : ℕ) else 0) =
    if union.bit o none then 1 else 0
  p : V
  p' : V
  gate : V
  pbits : ∀ t, D.inconsistent p (!(decide (t = zeroBits))) (xlabels t).val
  p'bits : ∀ t, D.inconsistent p' (!(decide (t = flip distinguished zeroBits))) (xlabels t).val
  gateOrth : BooleanWiring (D := D) (pairCoords gate p)
  gateOrthBits : ∀ o, gateOrth.bit o true = true → gateOrth.bit o false = false
  gateContains : BooleanWiring (D := D) (pairCoords gate p')
  gateContainsBits : ∀ o, gateContains.bit o true = true → gateContains.bit o false = true
  gateCommutes : BooleanWiring (D := D) (pairCoords gate diagonal)

namespace SignedWiring

variable {k : ℕ} (W : SignedWiring (D := D) k)

def quotientRow : SignedRow (D.QuotientRing F) k where
  X := D.quotientSigned F W.xquestion W.xlabels
  Z := D.quotientSigned F W.zquestion W.zlabels
  B u := D.quotientPositive F (W.term u)
  cross i j := by
    rw [D.quotientSigned_sign F W.xquestion W.xlabels W.x W.xbits i,
      D.quotientSigned_sign F W.zquestion W.zlabels W.z W.zbits j]
    by_cases hij : i = j
    · subst j
      simpa [signed] using (W.square i).anticommute F
    · simpa [signed, hij, pairCoords] using ((W.cross i j hij).signs_commute F false true).eq
  X_B i u := by
    rw [D.quotientSigned_sign F W.xquestion W.xlabels W.x W.xbits i]
    exact (W.xterm i u).sign_commutes F false true
  Z_B i u := by
    rw [D.quotientSigned_sign F W.zquestion W.zlabels W.z W.zbits i]
    exact (W.zterm i u).sign_commutes F false true

theorem affine_zero : (W.quotientRow F).affine W.distinguished = 0 := by
  let row := W.quotientRow F
  have he (u : Bits k) : D.quotientPositive F (W.e u) = row.Z.outcome u :=
    D.quotient_indicator F W.zquestion W.zlabels (W.e u) u (W.ebits u)
  have hp : D.quotientPositive F W.p = row.P :=
    D.quotient_indicator F W.xquestion W.xlabels W.p zeroBits W.pbits
  have hp' : D.quotientPositive F W.p' = row.P' W.distinguished :=
    D.quotient_indicator F W.xquestion W.xlabels W.p' (flip W.distinguished zeroBits) W.p'bits
  have hc (u : Bits k) :
      D.quotientPositive F (W.product u) = row.Z.outcome u * row.B u := by
    rw [← he]
    exact ((W.multiply u).joint F |>.and_eq 0 1 2 (W.multiplyBits u)).symm
  have hdiag : D.quotientPositive F W.diagonal = row.diagonal := by
    calc
      D.quotientPositive F W.diagonal = ∑ u, D.quotientPositive F (W.product u) :=
        ((W.union.joint F).union_eq some none W.unionBits).symm
      _ = row.diagonal := Finset.sum_congr rfl (fun u _ => hc u)
  apply row.affine_eq_zero_of_gate W.distinguished (D.quotientPositive F W.diagonal)
    (D.quotientPositive F W.gate) hdiag (graphProjection_star D.test F _)
  · rw [← hp]
    let Q := W.gateOrth.joint F
    change Q.positive false * Q.positive true = 0
    apply Q.eq_of_mul_outcome
    intro o
    rw [Q.mul_mul_outcome, zero_mul]
    change (if W.gateOrth.bit o false && W.gateOrth.bit o true then Q.outcome o else 0) = 0
    cases hb : W.gateOrth.bit o true
    · simp
    · simp [W.gateOrthBits o hb]
  · rw [← hp']
    exact (W.gateContains.joint F).inclusion false true W.gateContainsBits
  · exact W.gateCommutes.projections_commute F false true

end SignedWiring

/-- The graph enforces an element if a signed row computes a positive
integer multiple of it in the error quotient. -/
def Enforces (D : Contexts V C O) (F : ∀ i, Occ V O → Assignment (Fin (n i)))
    (a : D.QuotientRing F) : Prop :=
  ∃ (k : ℕ) (W : SignedWiring (D := D) k) (d : ℕ), 0 < d ∧
    (W.quotientRow F).affine W.distinguished = d • a

/-- An enforced affine element vanishes in the quotient. -/
theorem enforced_zero (D : Contexts V C O) (F : ∀ i, Occ V O → Assignment (Fin (n i)))
    (a : D.QuotientRing F) (h : D.Enforces F a) : a = 0 := by
  obtain ⟨k, W, d, hd, he⟩ := h
  have hz : (d : ℚ) • a = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← he, W.affine_zero]
  have hn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    a = (d : ℚ)⁻¹ • ((d : ℚ) • a) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = 0 := by rw [hz, smul_zero]

end
end Networks.Dove.Contexts
