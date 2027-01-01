import Networks.MatrixCompileSeedRow
import Networks.SeedRowsGate
import Networks.SeedTableauArithGate

/-! The six tableau gate tags have static polynomial forms in three
register operands. -/

namespace Networks.MatrixCompile.GateRow

open Networks.SeedCircuit
open Networks.SeedRows (Polynomial Slots wireSlot pinSlot)
open Networks.SeedRows.Polynomial

inductive Operand where
  | out | left | right
  deriving DecidableEq

private def choice {ι : Type} (p : Polynomial ι) (b : Bool) : Polynomial ι :=
  if b then p else one.sub p

def pattern (tag : ℕ) (b c : Bool) : Polynomial Operand :=
  let out := letter Operand.out
  let left := letter Operand.left
  let right := letter Operand.right
  match tag with
  | 0 => choice out true
  | 1 => choice out false
  | 2 => (choice out b).mul (choice left b)
  | 3 => (choice out (!(b && c))).mul ((choice left b).mul (choice right c))
  | 4 => (choice out (!(b || c))).mul ((choice left b).mul (choice right c))
  | _ => out.sub left

def rename {ι σ : Type} (f : ι → σ) (p : Polynomial ι) : Polynomial σ :=
  p.map fun t => (t.1, t.2.map f)

@[simp] theorem rename_one {ι σ : Type} (f : ι → σ) : rename f one = one := rfl
@[simp] theorem rename_letter {ι σ : Type} (f : ι → σ) (i : ι) :
    rename f (letter i) = letter (f i) := rfl

@[simp] theorem rename_sub {ι σ : Type} (f : ι → σ) (p q : Polynomial ι) :
    rename f (p.sub q) = (rename f p).sub (rename f q) := by
  simp [rename, sub, neg, List.map_map, Function.comp_def]

@[simp] theorem rename_mul {ι σ : Type} (f : ι → σ) (p q : Polynomial ι) :
    rename f (p.mul q) = (rename f p).mul (rename f q) := by
  simp [rename, mul, mulTerm, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

@[simp] private theorem rename_choice {ι σ : Type} (f : ι → σ) (p : Polynomial ι) (b : Bool) :
    rename f (choice p b) = choice (rename f p) b := by
  cases b <;> simp [choice]

def leftAddress (tag m a : ℕ) : ℕ :=
  if tag = 5 then a else if 2 ≤ tag then m+a else 0

def rightAddress (tag m b : ℕ) : ℕ :=
  if tag = 3 ∨ tag = 4 then m+b else 0

def address (tag m i a b : ℕ) : Operand → ℕ
  | .out => m+i
  | .left => leftAddress tag m a
  | .right => rightAddress tag m b

private theorem choice_bounded {ι : Type} (i : ι) (b : Bool) :
    Bounded (choice (letter i) b) 2 1 := by
  cases b
  · exact (Bounded.one.mono (Nat.le_refl 1) (by decide)).sub (Bounded.letter i)
  · exact (Bounded.letter i).mono (by decide) le_rfl

theorem pattern_bounded (tag : ℕ) (b c : Bool) : Bounded (pattern tag b c) 8 3 := by
  rcases tag with _ | _ | _ | _ | _ | tag
  · exact (choice_bounded _ _).mono (by decide) (by decide)
  · exact (choice_bounded _ _).mono (by decide) (by decide)
  · exact ((choice_bounded _ _).mul (choice_bounded _ _)).mono (by decide) (by decide)
  · exact (choice_bounded _ _).mul ((choice_bounded _ _).mul (choice_bounded _ _))
  · exact (choice_bounded _ _).mul ((choice_bounded _ _).mul (choice_bounded _ _))
  · exact ((Bounded.letter _).sub (Bounded.letter _)).mono (by decide) (by decide)

theorem rename_bounded {ι σ : Type} (f : ι → σ) {p : Polynomial ι} {T D : ℕ}
    (h : Bounded p T D) : Bounded (rename f p) T D := by
  refine ⟨by simpa [rename] using h.1, ?_⟩
  intro t ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  simpa using h.2 q hq

variable {m : ℕ}

/-- The address function is valid on all three operands, including the
positions set to zero for gates that have fewer than two parents. -/
theorem address_lt (C : Circuit m) (l : ℕ) (i : Fin C.n) {tag a b : ℕ}
    (ht : tag < 6) (ha : tag = 5 → a < m)
    (hg : C.gate i = SeedTableauArith.decode tag a b) (r : Operand) :
    address tag m i.val a b r < m + C.n + l + 1 := by
  have ha2 (h : 2 ≤ tag ∧ tag < 5) : a < C.n := by
    apply (C.ordered i a ?_).trans i.isLt
    rw [hg]
    interval_cases tag <;> first | omega | simp [SeedTableauArith.decode, Gate.parents]
  have hb (h : tag = 3 ∨ tag = 4) : b < C.n := by
    apply (C.ordered i b ?_).trans i.isLt
    rw [hg]
    rcases h with rfl | rfl <;> simp [SeedTableauArith.decode, Gate.parents]
  cases r
  · have := i.isLt
    simp [address]
    omega
  · change leftAddress tag m a < _
    unfold leftAddress
    split_ifs with h5 h2
    · have := ha h5
      omega
    · have := ha2 (by omega)
      omega
    · omega
  · change rightAddress tag m b < _
    unfold rightAddress
    split_ifs with hb'
    · have := hb hb'
      omega
    · omega

def slot (C : Circuit m) (l : ℕ) (i : Fin C.n) {tag a b : ℕ}
    (ht : tag < 6) (ha : tag = 5 → a < m)
    (hg : C.gate i = SeedTableauArith.decode tag a b) (r : Operand) : Slots m C.n l :=
  ⟨address tag m i.val a b r, address_lt C l i ht ha hg r⟩

theorem pattern_eq_gateRow (C : Circuit m) (l : ℕ) (i : Fin C.n) {tag a b : ℕ}
    (hTag : tag < 6) (hInput : tag = 5 → a < m)
    (hGate : C.gate i = SeedTableauArith.decode tag a b) (x y : Bool) :
    rename (slot C l i hTag hInput hGate) (pattern tag x y) = SeedRows.gateRow C l i x y := by
  unfold SeedRows.gateRow
  rw [hGate]
  interval_cases tag
  · rfl
  · rfl
  · have hpa : a < C.n := (C.ordered i a (by
      rw [hGate]; simp [SeedTableauArith.decode, Gate.parents])).trans i.isLt
    change _ = (choice (letter (wireSlot m l i)) (!(!x))).mul
      (choice (if ha : a < C.n then letter (wireSlot m l ⟨a,ha⟩) else []) x)
    rw [dite_eq_left hpa]
    cases x <;> simp [pattern, slot, address, leftAddress, choice, wireSlot]
  · have hpa : a < C.n := (C.ordered i a (by
      rw [hGate]; simp [SeedTableauArith.decode, Gate.parents])).trans i.isLt
    have hpb : b < C.n := (C.ordered i b (by
      rw [hGate]; simp [SeedTableauArith.decode, Gate.parents])).trans i.isLt
    change _ = (choice (letter (wireSlot m l i)) (!(x && y))).mul
      ((choice (if ha : a < C.n then letter (wireSlot m l ⟨a,ha⟩) else []) x).mul
      (choice (if hb : b < C.n then letter (wireSlot m l ⟨b,hb⟩) else []) y))
    rw [dite_eq_left hpa, dite_eq_left hpb]
    simp [pattern, slot, address, leftAddress, rightAddress, wireSlot]
  · have hpa : a < C.n := (C.ordered i a (by
      rw [hGate]; simp [SeedTableauArith.decode, Gate.parents])).trans i.isLt
    have hpb : b < C.n := (C.ordered i b (by
      rw [hGate]; simp [SeedTableauArith.decode, Gate.parents])).trans i.isLt
    change _ = (choice (letter (wireSlot m l i)) (!(x || y))).mul
      ((choice (if ha : a < C.n then letter (wireSlot m l ⟨a,ha⟩) else []) x).mul
      (choice (if hb : b < C.n then letter (wireSlot m l ⟨b,hb⟩) else []) y))
    rw [dite_eq_left hpa, dite_eq_left hpb]
    simp [pattern, slot, address, leftAddress, rightAddress, wireSlot]
  · have h := hInput rfl
    simp [pattern, slot, address, leftAddress, SeedTableauArith.decode, h, wireSlot, pinSlot]

end Networks.MatrixCompile.GateRow
