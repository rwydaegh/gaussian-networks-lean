import Networks.DoveAux

/-! A common amplification for all zero rows of each finite exact model. -/

namespace Networks.Dove.Presentation

noncomputable section

open scoped BigOperators

variable {A L Z : Type} (P : Presentation A L Z)

/-- A finite real matrix model of a projection presentation. -/
structure Instance where
  d : ℕ
  hd : 0 < d
  X : A → Mat d
  model : P.Models X

/-- The constants and original variables, followed by the auxiliary names of
each affine row. -/
abbrev Name := Option (Option A) ⊕ Σ l : L, Aux (P.linear l).padding.k

def label (a : A) : P.Name := .inl (some (some a))

variable [Fintype L]

/-- The number of auxiliary factors shared by the affine rows of the presentation. -/
def width : ℕ := Finset.univ.sup fun l : L => (P.linear l).padding.k

theorem padding_le_width (l : L) : (P.linear l).padding.k ≤ P.width :=
  Finset.le_sup (f := fun l : L => (P.linear l).padding.k) (Finset.mem_univ l)

/-- Amplified matrix size for this exact instance. -/
def size (i : P.Instance) : ℕ :=
  (exists_magicBank P.width i.d i.hd).choose

theorem size_pos (i : P.Instance) : 0 < P.size i :=
  (exists_magicBank P.width i.d i.hd).choose_spec.1

def bank (i : P.Instance) : MagicBank P.width i.d (P.size i) :=
  Classical.choice (exists_magicBank P.width i.d i.hd).choose_spec.2

omit [Fintype L] in
private theorem slotEval_projection (i : P.Instance) (s : Option (Option A)) :
    Projection (Linear.slotEval i.X s) := by
  rcases s with _ | (_ | a)
  · exact ⟨star_zero _, zero_mul _⟩
  · exact ⟨star_one _, one_mul _⟩
  · exact i.model.1 a

/-- The value of an original variable or constant in the common amplification. -/
def slot (i : P.Instance) (s : Option (Option A)) : Mat (P.size i) :=
  (P.bank i).amp (Linear.slotEval i.X s)

theorem slot_projection (i : P.Instance) (s : Option (Option A)) : Projection (P.slot i s) := by
  let h := P.slotEval_projection i s
  constructor
  · change star ((P.bank i).amp _) = (P.bank i).amp _
    rw [← map_star, h.selfAdjoint]
  · change (P.bank i).amp _ * (P.bank i).amp _ = (P.bank i).amp _
    rw [← map_mul, h.idempotent]

/-- The exact signed row with terms read from the common amplification. -/
def data (l : L) (i : P.Instance) :
    BankRow (fun u => P.slot i ((P.linear l).padding.terms u)) (P.linear l).padding.j := by
  let p := (P.linear l).padding
  have hz : (∑ u, signed (u p.j) (Linear.slotEval i.X (p.terms u))) = 0 := by
    rw [p.eval, i.model.2.1 l, smul_zero]
  exact Classical.choice (bank_row (P.bank i) (P.padding_le_width l)
    (fun u => Linear.slotEval i.X (p.terms u)) p.j
    (fun u => P.slotEval_projection i (p.terms u)) hz)

/-- Projection assignments on all original and auxiliary names. -/
def family : Family P.Name P.Instance P.size where
  X i
    | .inl s => P.slot i s
    | .inr ⟨l, a⟩ => (P.data l i).value a
  proj i
    | .inl s => P.slot_projection i s
    | .inr ⟨l, a⟩ =>
        (P.data l i).value_projection
          (fun u => P.slot_projection i ((P.linear l).padding.terms u)) a

@[simp] theorem family_slot (i : P.Instance) (s : Option (Option A)) :
    P.family.X i (.inl s) = (P.bank i).amp (Linear.slotEval i.X s) := rfl

@[simp] theorem family_aux (i : P.Instance) (l : L) (a : Aux (P.linear l).padding.k) :
    P.family.X i (.inr ⟨l, a⟩) = (P.data l i).value a := rfl

/-- The common amplification preserves every original normalized trace. -/
theorem family_tau (i : P.Instance) (a : A) :
    Capacity.Edge.tau (P.family.X i (P.label a)) = Capacity.Edge.tau (i.X a) :=
  (P.bank i).tau_amp (i.X a)

/-- The zero-product relations descend from the original instance to the amplified family. -/
theorem family_zero (i : P.Instance) (z : Z) :
    (if (P.zero z).2.1 then 1 - P.family.X i (P.label (P.zero z).1)
      else P.family.X i (P.label (P.zero z).1)) *
      P.family.X i (P.label (P.zero z).2.2) = 0 := by
  have h := i.model.2.2 z
  have hm := congrArg (fun M => (P.bank i).amp M) h
  cases hb : (P.zero z).2.1 <;> simpa [hb, label, Linear.slotEval, map_sub] using hm

#print axioms family_tau
#print axioms family_zero

end
end Networks.Dove.Presentation
