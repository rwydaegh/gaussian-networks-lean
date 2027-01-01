import Networks.ICSumDensityTable
import Capacity.Halting
import Mathlib.Data.List.GetD

/-! A total syntax for one finite-table sender and receiver. Indices outside
the chosen alphabets are interpreted modulo the corresponding cardinalities. -/

noncomputable section

namespace Networks.ICSum

open Letters.Channel Letters.Operational Capacity

abbrev Raw := ℕ × List (List QCode) × List (ℕ × QCode) × List (List Bool × ℕ)

namespace Raw

def word (c : Raw) (m t : ℕ) : QCode :=
  (c.2.1.getI m).getI t

def tests (c : Raw) (n : ℕ) : List (Fin (n+1) × ℚ) :=
  c.2.2.1.map (fun p => (Fin.ofNat (n+1) p.1, p.2.val))

def read (c : Raw) (bits : List Bool) : ℕ :=
  (c.2.2.2.foldr (fun p acc => if p.1 = bits then p.2 else acc) 0) % (c.1+1)

theorem read_lt (c : Raw) (bits : List Bool) : c.read bits < c.1+1 :=
  Nat.mod_lt _ (Nat.succ_pos _)

def user (c : Raw) (n : ℕ) : User (n+1) where
  M := Fin (c.1 + 1)
  X m := WithLp.toLp 2 (fun t => ((c.word m.val t.val).val : ℝ))
  decode x := ⟨c.read (record (c.tests n) x), c.read_lt _⟩
  measurable_decode := measurable_lookup (c.tests n)
    (fun bits => (⟨c.read bits, c.read_lt _⟩ : Fin (c.1+1)))

@[simp] theorem card (c : Raw) (n : ℕ) : Fintype.card (c.user n).M = c.1+1 :=
  Fintype.card_fin _

theorem X_apply (c : Raw) (n : ℕ) (m : Fin (c.1+1)) (t : Fin (n+1)) :
    (c.user n).X m t = ((c.word m.val t.val).val : ℝ) := rfl

theorem decode_val (c : Raw) (n : ℕ) (x : Space (n+1)) :
    ((c.user n).decode x : Fin (c.1+1)).val = c.read (record (c.tests n) x) := rfl

end Raw

end Networks.ICSum
