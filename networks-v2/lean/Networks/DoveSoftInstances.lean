import Networks.DoveInstances
import Networks.DoveSoftBankAux
import Networks.DoveSoftCatalog
import Networks.DoveCost

/-! Common amplification for presentation models with small affine residuals. -/

namespace Networks.Dove.Presentation

open scoped BigOperators Matrix

noncomputable section

variable {A L Z : Type} (P : Presentation A L Z)

/-- A finite real projection model with exact zero products and small affine residuals. -/
structure SoftInstance where
  d : ℕ
  hd : 0 < d
  X : A → Mat d
  proj : ∀ a, Projection (X a)
  zero : ∀ z, P.zeroEval X z = 0
  t : ℝ
  ht : 0 < t
  rows : ∀ l, Capacity.Edge.sqNorm ((P.linear l).eval X) ≤ t ^ 4

variable [Fintype L]

/-- A common tolerance multiplier after clearing every row's denominators. -/
def factor : ℝ :=
  256 * (1 + ∑ l, (((P.linear l).padding.d : ℝ)) ^ 2)

theorem factor_nonneg : 0 ≤ P.factor := by
  unfold factor
  positivity

private theorem factor_ge : 256 ≤ P.factor := by
  unfold factor
  have h : 0 ≤ ∑ l, (((P.linear l).padding.d : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private theorem factor_ge_row (l : L) : 256 * ((P.linear l).padding.d : ℝ) ^ 2 ≤ P.factor := by
  unfold factor
  have h : ((P.linear l).padding.d : ℝ) ^ 2 ≤ ∑ l, (((P.linear l).padding.d : ℝ)) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg ((P.linear b).padding.d : ℝ))
      (Finset.mem_univ l)
  linarith

/-- Dimension of the common amplification for all rows of an approximate instance. -/
def softSize (i : P.SoftInstance) : ℕ :=
  (exists_magicBank P.width i.d i.hd).choose

theorem softSize_pos (i : P.SoftInstance) : 0 < P.softSize i :=
  (exists_magicBank P.width i.d i.hd).choose_spec.1

def softBank (i : P.SoftInstance) : MagicBank P.width i.d (P.softSize i) :=
  Classical.choice (exists_magicBank P.width i.d i.hd).choose_spec.2

omit [Fintype L] in
private theorem softSlotEval_projection (i : P.SoftInstance) (s : Option (Option A)) :
    Projection (Linear.slotEval i.X s) := by
  rcases s with _ | (_ | a)
  · exact ⟨star_zero _, zero_mul _⟩
  · exact ⟨star_one _, one_mul _⟩
  · exact i.proj a

/-- The value of an original variable or constant in the common amplification. -/
def softSlot (i : P.SoftInstance) (s : Option (Option A)) : Mat (P.softSize i) :=
  (P.softBank i).amp (Linear.slotEval i.X s)

theorem softSlot_projection (i : P.SoftInstance) (s : Option (Option A)) :
    Projection (P.softSlot i s) := by
  let h := P.softSlotEval_projection i s
  constructor
  · change star ((P.softBank i).amp _) = (P.softBank i).amp _
    rw [← map_star, h.selfAdjoint]
  · change (P.softBank i).amp _ * (P.softBank i).amp _ = (P.softBank i).amp _
    rw [← map_mul, h.idempotent]

private theorem sqNorm_nsmul {d : ℕ} (X : Mat d) (k : ℕ) :
    Capacity.Edge.sqNorm (k • X) = (k : ℝ) ^ 2 * Capacity.Edge.sqNorm X := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [Capacity.Edge.sqNorm, Capacity.Edge.tau, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The signed row with its soft gate, padded and read in the common amplification. -/
def softData (l : L) (i : P.SoftInstance) :
    SoftBankRow (fun u => P.softSlot i ((P.linear l).padding.terms u))
      (P.linear l).padding.j (P.factor * i.t ^ 2) := by
  let p := (P.linear l).padding
  have h1 : 256 * i.t ^ 2 ≤ P.factor * i.t ^ 2 :=
    mul_le_mul_of_nonneg_right P.factor_ge (sq_nonneg _)
  have h2 : 256 * Capacity.Edge.sqNorm
      (∑ u, signed (u p.j) (Linear.slotEval i.X (p.terms u))) / i.t ^ 2 ≤ P.factor * i.t ^ 2 := by
    rw [p.eval, sqNorm_nsmul]
    calc
      _ ≤ 256 * ((p.d : ℝ) ^ 2 * i.t ^ 4) / i.t ^ 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (i.rows l) (sq_nonneg _))
            (by norm_num)) (sq_nonneg _)
      _ = 256 * (p.d : ℝ) ^ 2 * i.t ^ 2 := by
        field_simp [ne_of_gt i.ht]
      _ ≤ P.factor * i.t ^ 2 :=
        mul_le_mul_of_nonneg_right (P.factor_ge_row l) (sq_nonneg _)
  exact Classical.choice (soft_bank_row (P.softBank i) (P.padding_le_width l)
    (fun u => Linear.slotEval i.X (p.terms u)) p.j
    (fun u => P.softSlotEval_projection i (p.terms u)) i.t i.ht (P.factor * i.t ^ 2) h1 h2)

/-- The named projection family and its common per-instance tolerance. -/
def softFamily : SoftFamily P.Name P.SoftInstance P.softSize where
  X i
    | .inl s => P.softSlot i s
    | .inr ⟨l, a⟩ => (P.softData l i).value a
  proj i
    | .inl s => P.softSlot_projection i s
    | .inr ⟨l, a⟩ =>
        (P.softData l i).value_projection
          (fun u => P.softSlot_projection i ((P.linear l).padding.terms u)) a
  tol i := P.factor * i.t ^ 2
  nonneg i := mul_nonneg P.factor_nonneg (sq_nonneg i.t)

@[simp] theorem softFamily_slot (i : P.SoftInstance) (s : Option (Option A)) :
    P.softFamily.X i (.inl s) = (P.softBank i).amp (Linear.slotEval i.X s) := rfl

@[simp] theorem softFamily_aux (i : P.SoftInstance) (l : L) (a : Aux (P.linear l).padding.k) :
    P.softFamily.X i (.inr ⟨l, a⟩) = (P.softData l i).value a := rfl

/-- The amplification preserves every original normalized trace. -/
theorem softFamily_tau (i : P.SoftInstance) (a : A) :
    Capacity.Edge.tau (P.softFamily.X i (P.label a)) = Capacity.Edge.tau (i.X a) :=
  (P.softBank i).tau_amp (i.X a)

/-- Exact zero products of the input are preserved by the amplified assignments. -/
theorem softFamily_zero (i : P.SoftInstance) (z : Z) :
    (if (P.zero z).2.1 then 1 - P.softFamily.X i (P.label (P.zero z).1)
      else P.softFamily.X i (P.label (P.zero z).1)) *
      P.softFamily.X i (P.label (P.zero z).2.2) = 0 := by
  have h := i.zero z
  have hm := congrArg (fun M => (P.softBank i).amp M) h
  cases hb : (P.zero z).2.1 <;> simpa [zeroEval, hb, label, Linear.slotEval, map_sub] using hm

end

end Networks.Dove.Presentation
