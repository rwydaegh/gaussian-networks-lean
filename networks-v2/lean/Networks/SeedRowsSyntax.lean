import Networks.SeedRowsPoly
import Networks.SeedSignsBase

/-! Slot layout and sign-conditioned tests for the finite row compiler. -/

namespace Networks.SeedRows

open Networks.MatrixClock Networks.MatrixPrintWords
open Networks.SeedRows.Polynomial

abbrev Slots (m w l : ℕ) := Fin (m + w + l + 1)

def pinSlot {m : ℕ} (w l : ℕ) (i : Fin m) : Slots m w l :=
  Fin.castLE (by omega) i

def wireSlot (m : ℕ) {w : ℕ} (l : ℕ) (i : Fin w) : Slots m w l :=
  ⟨m + i.val, by have := i.isLt; omega⟩

def signSlot (m w : ℕ) {l : ℕ} (i : Fin l) : Slots m w l :=
  ⟨m + w + i.val, by have := i.isLt; omega⟩

structure Candidate (w l : ℕ) where
  i : Fin l
  j : Fin l
  k : Fin l
  negative : Bool
  out : Fin w

def Candidate.triple {w l : ℕ} (row : Candidate w l) : SeedSigns.Triple :=
  (row.i.val, row.j.val, row.k.val, row.negative)

def wireAssignment {m w l N : ℕ} (Z : Slots m w l → Mat N) (i : Fin w) : Mat N :=
  Z (wireSlot m l i)

def signAssignment {m w l N : ℕ} (Z : Slots m w l → Mat N) (j : ℕ) : Mat N :=
  if h : j < l then Z (signSlot m w ⟨j, h⟩) else 0

@[simp] theorem signAssignment_apply {m w l N : ℕ} (Z : Slots m w l → Mat N) (j : Fin l) :
    signAssignment Z j.val = Z (signSlot m w j) := by
  simp [signAssignment, j.isLt]

theorem wireAssignment_projection {m w l N : ℕ} (Z : Slots m w l → Mat N)
    (hZ : ∀ j, Capacity.Edge.IsProjection (Z j)) (i : Fin w) :
    Capacity.Edge.IsProjection (wireAssignment Z i) :=
  hZ (wireSlot m l i)

theorem signAssignment_projection {m w l N : ℕ} (Z : Slots m w l → Mat N)
    (hZ : ∀ j, Capacity.Edge.IsProjection (Z j)) (i : ℕ) :
    Capacity.Edge.IsProjection (signAssignment Z i) := by
  unfold signAssignment
  split
  · exact hZ _
  · exact ⟨by simp, by simp⟩

def commutator {ι : Type*} (p q : Polynomial ι) : Polynomial ι :=
  (p.mul q).sub (q.mul p)

@[simp] theorem eval_commutator {ι : Type*} {N : ℕ} (Z : ι → Mat N) (p q : Polynomial ι) :
    eval Z (commutator p q) = eval Z p * eval Z q - eval Z q * eval Z p := by
  simp [commutator]

def commRow (m : ℕ) {w : ℕ} (l : ℕ) (i j : Fin w) : Polynomial (Slots m w l) :=
  commutator (letter (wireSlot m l i)) (letter (wireSlot m l j))

@[simp] theorem eval_commRow {m w l N : ℕ} (Z : Slots m w l → Mat N) (i j : Fin w) :
    eval Z (commRow m l i j) =
      wireAssignment Z i * wireAssignment Z j - wireAssignment Z j * wireAssignment Z i := by
  simp [commRow, wireAssignment]

private def reflectionPoly {ι : Type*} (i : ι) : Polynomial ι :=
  one.sub (letter i ++ letter i)

private theorem eval_reflectionPoly {ι : Type*} {N : ℕ} (Z : ι → Mat N) (i : ι) :
    eval Z (reflectionPoly i) = SeedSigns.reflection (Z i) := by
  simp [reflectionPoly, eval_append, SeedSigns.reflection, two_smul]

private def signedPoly {ι : Type*} (b : Bool) (p : Polynomial ι) : Polynomial ι :=
  if b then p.neg else p

private theorem eval_signedPoly {ι : Type*} {N : ℕ} (Z : ι → Mat N) (b : Bool) (p : Polynomial ι) :
    eval Z (signedPoly b p) = (if b then -eval Z p else eval Z p) := by
  cases b <;> simp [signedPoly]

private def signDefect {m w l : ℕ} (row : Candidate w l) (t : Fin 4) :
    Polynomial (Slots m w l) :=
  let A := reflectionPoly (signSlot m w row.i)
  let B := reflectionPoly (signSlot m w row.j)
  let C := reflectionPoly (signSlot m w row.k)
  ![(A.mul B).sub (signedPoly row.negative C), commutator A B, commutator A C, commutator B C] t

/-- Each polynomial is multiplied on the right by its activation wire. -/
def signRow (m : ℕ) {w l : ℕ} (row : Candidate w l) (t : Fin 4) :
    Polynomial (Slots m w l) :=
  (signDefect row t).mul (letter (wireSlot m l row.out))

@[simp] theorem eval_signRow {m w l N : ℕ} (Z : Slots m w l → Mat N)
    (row : Candidate w l) (t : Fin 4) :
    eval Z (signRow m row t) =
      SeedSigns.defects (signAssignment Z) row.triple t * wireAssignment Z row.out := by
  fin_cases t <;>
    simp [signRow, signDefect, eval_reflectionPoly, eval_signedPoly, SeedSigns.defects,
      Candidate.triple, wireAssignment]

theorem commRow_bounded (m : ℕ) {w : ℕ} (l : ℕ) (i j : Fin w) :
    Bounded (commRow m l i j) 18 3 := by
  have hi := Bounded.letter (wireSlot m l i)
  have hj := Bounded.letter (wireSlot m l j)
  exact ((hi.mul hj).sub (hj.mul hi)).mono (by decide) (by decide)

private theorem reflectionPoly_bounded {ι : Type*} (i : ι) : Bounded (reflectionPoly i) 3 1 :=
  (Bounded.one.mono (Nat.le_refl 1) (by decide)).sub
    ((Bounded.letter i).append (Bounded.letter i))

private theorem signedPoly_bounded {ι : Type*} {p : Polynomial ι} {t d : ℕ}
    (b : Bool) (h : Bounded p t d) : Bounded (signedPoly b p) t d := by
  cases b
  · exact h
  · exact h.neg

theorem signRow_bounded (m : ℕ) {w l : ℕ} (row : Candidate w l) (t : Fin 4) :
    Bounded (signRow m row t) 18 3 := by
  have ha := reflectionPoly_bounded (signSlot m w row.i)
  have hb := reflectionPoly_bounded (signSlot m w row.j)
  have hc := reflectionPoly_bounded (signSlot m w row.k)
  have hd : Bounded (signDefect row t : Polynomial (Slots m w l)) 18 2 := by
    fin_cases t
    · simpa [signDefect] using ((ha.mul hb).sub
        ((signedPoly_bounded row.negative hc).mono (Nat.le_refl 3) (by decide))).mono
          (by decide : 12 ≤ 18) (Nat.le_refl 2)
    · simpa [signDefect, commutator] using (ha.mul hb).sub (hb.mul ha)
    · simpa [signDefect, commutator] using (ha.mul hc).sub (hc.mul ha)
    · simpa [signDefect, commutator] using (hb.mul hc).sub (hc.mul hb)
  exact hd.mul (Bounded.letter _)

end Networks.SeedRows
