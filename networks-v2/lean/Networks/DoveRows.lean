import Networks.DoveLinear
import Mathlib.Data.Fin.VecNotation

/-! A finite affine presentation with indexed variables and rows for the
three corners, the designated reward, and the prescribed words and triples. -/

namespace Networks.Dove.System

noncomputable section

variable {V J : Type} (S : System V J) [Fintype V] [Fintype J] [DecidableEq V]

abbrev Node := Fin 3 ⊕ Unit ⊕ ((Fin 3 × Bool) × ↥S.words) ⊕ ↥S.triples
abbrev Line := Unit ⊕ (Fin 3 × ↥S.words) ⊕ ↥S.triples ⊕ J
abbrev Link := Fin 3 ⊕ ((Fin 3 × Bool) × ↥S.words) ⊕ Bool

def leftIndex : Fin 3 → Fin 3 := ![0,1,0]
def rightIndex : Fin 3 → Fin 3 := ![1,2,2]
def outsideIndex : Fin 3 → Fin 3 := ![2,0,1]

def listed (w : Word V) : ↥S.words :=
  if h : w ∈ S.words then ⟨w,h⟩ else ⟨[], S.nil_mem_words⟩

@[simp] theorem listed_of_mem {w : Word V} (h : w ∈ S.words) : (S.listed w).val = w := by
  simp [listed, h]

def base (i : Fin 3) : S.Node := .inl i
def bonus : S.Node := .inr (.inl ())
def port (p : Fin 3) (b : Bool) (w : Word V) : S.Node :=
  .inr (.inr (.inl ((p,b), S.listed w)))
def tri (t : ↥S.triples) : S.Node := .inr (.inr (.inr t))

open Linear in
def tRow (p : Fin 3) (w : Word V) : Linear S.Node :=
  natMul 2 (atom (S.port p false w)) -
    (atom (S.base (leftIndex p)) + atom (S.base (rightIndex p)))

open Linear in
def linearRow : S.Line → Linear S.Node
  | .inl _ => atom (S.base 0) + atom (S.base 1) + atom (S.base 2) - 1
  | .inr (.inl (p,w)) =>
    let e := atom (S.base (leftIndex p))
    let f := atom (S.base (rightIndex p))
    natMul 3 (S.tRow p w.val) + natMul 4 (e - f) -
      natMul 5 (natMul 2 (atom (S.port p true w.val)) - (e + f))
  | .inr (.inr (.inl t)) =>
    1 + S.tRow 0 t.val.1 + S.tRow 1 t.val.2.1 + S.tRow 2 t.val.2.2 -
      natMul 3 (atom (S.tri t))
  | .inr (.inr (.inr j)) => row (S.tRow 0) ((S.residual j).expand S.kind)

def zeroRow : S.Link → S.Node × Bool × S.Node
  | .inl p => (S.base (leftIndex p), false, S.base (rightIndex p))
  | .inr (.inl ((p,b),w)) => (S.base (outsideIndex p), false, S.port p b w.val)
  | .inr (.inr false) => (S.port 0 false [], true, S.bonus)
  | .inr (.inr true) => (S.port 0 false [Letter.pos S.reward false], true, S.bonus)

def presentation : Presentation S.Node S.Line S.Link :=
  ⟨S.bonus, S.linearRow, S.zeroRow⟩

variable {R : Type} [Ring R] [StarRing R] [Algebra ℚ R] (Y : S.Node → R)

def block (p : Fin 3) (w : Word V) : R :=
  2 * Y (S.port p false w) - (Y (S.base (leftIndex p)) + Y (S.base (rightIndex p)))

structure Rows : Prop where
  proj : ∀ a, Projection (Y a)
  partition : Y (S.base 0) + Y (S.base 1) + Y (S.base 2) = 1
  orthogonal : ∀ p, Y (S.base (leftIndex p)) * Y (S.base (rightIndex p)) = 0
  outside : ∀ p b w, w ∈ S.words → Y (S.base (outsideIndex p)) * Y (S.port p b w) = 0
  pair : ∀ p w, w ∈ S.words →
      3 * S.block Y p w + 4 * (Y (S.base (leftIndex p)) - Y (S.base (rightIndex p))) =
        5 * (2 * Y (S.port p true w) -
          (Y (S.base (leftIndex p)) + Y (S.base (rightIndex p))))
  triangle : ∀ t : ↥S.triples, 1 + S.block Y 0 t.val.1 + S.block Y 1 t.val.2.1 +
      S.block Y 2 t.val.2.2 = 3 * Y (S.tri t)
  affine : ∀ j, Affine.algebraEval (S.block Y 0) ((S.residual j).expand S.kind) = 0
  below_one : (1 - Y (S.port 0 false [])) * Y S.bonus = 0
  below_readout : (1 - Y (S.port 0 false [Letter.pos S.reward false])) * Y S.bonus = 0

omit [StarRing R] in
@[simp] theorem eval_tRow (p : Fin 3) (w : Word V) :
    (S.tRow p w).eval Y = S.block Y p w := by
  simp [tRow, block]

theorem presentation_models_iff : S.presentation.Models Y ↔ S.Rows Y := by
  constructor
  · rintro ⟨h, l, z⟩
    refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [presentation, linearRow, sub_eq_zero] using l (.inl ())
    · intro p
      simpa [presentation, zeroRow] using z (.inl p)
    · intro p b w hw
      simpa [presentation, zeroRow] using z (.inr (.inl ((p,b),⟨w, hw⟩)))
    · intro p w hw
      simpa [presentation, linearRow, sub_eq_zero] using l (.inr (.inl (p,⟨w, hw⟩)))
    · intro t
      simpa [presentation, linearRow, sub_eq_zero] using l (.inr (.inr (.inl t)))
    · intro j
      simpa [presentation, linearRow, Linear.eval_row] using l (.inr (.inr (.inr j)))
    · simpa [presentation, zeroRow] using z (.inr (.inr false))
    · simpa [presentation, zeroRow] using z (.inr (.inr true))
  · intro h
    refine ⟨h.proj, ?_, ?_⟩
    · rintro (_ | (⟨p,w⟩ | (t | j)))
      · simpa [presentation, linearRow, sub_eq_zero] using h.partition
      · simpa [presentation, linearRow, sub_eq_zero] using h.pair p w.val w.property
      · simpa [presentation, linearRow, sub_eq_zero] using h.triangle t
      · simpa [presentation, linearRow, Linear.eval_row] using h.affine j
    · rintro (p | (⟨⟨p,b⟩,w⟩ | b))
      · simpa [presentation, zeroRow] using h.orthogonal p
      · simpa [presentation, zeroRow] using h.outside p b w.val w.property
      · cases b
        · simpa [presentation, zeroRow] using h.below_one
        · simpa [presentation, zeroRow] using h.below_readout

end
end Networks.Dove.System
