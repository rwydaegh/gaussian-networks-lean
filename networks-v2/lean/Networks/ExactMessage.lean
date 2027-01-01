import Networks.ExactRates
import Mathlib.Algebra.BigOperators.Fin

/-!
The binary alphabet and ideal digital operations in an exact relay packet.
The two gate lengths can differ in each cell. The common index and private
index together reveal the column parities to U. The same private index
reveals the independent fresh word to the destination.
-/

namespace Networks.Exact.PacketLengths

open Finset
open scoped BigOperators

variable {k : ℕ} (L : PacketLengths k)

/-- The four independent parts of the two gate indices in one cell. -/
abbrev Cell (i : Fin k) :=
  (PayloadBits (L.core i) × PayloadBits (L.a - L.core i)) ×
    (PayloadBits (L.d - L.core i) × PayloadBits (L.core i))

abbrev Message (m : ℕ) :=
  (Fin m → (i : Fin k) → L.Cell i) × (PayloadBits L.privateLen × PayloadBits L.freshLen)

theorem card_cell (i : Fin k) (ha : L.core i ≤ L.a) (hd : L.core i ≤ L.d) :
    Fintype.card (L.Cell i) = 2 ^ (L.a + L.d) := by
  simp only [Cell, Fintype.card_prod, card_payloadBits, ← pow_add]
  rw [Nat.add_comm (L.core i) (L.a - L.core i), Nat.sub_add_cancel ha, Nat.sub_add_cancel hd]

theorem card_message (m : ℕ) (ha : ∀ i, L.core i ≤ L.a) (hd : ∀ i, L.core i ≤ L.d) :
    Fintype.card (L.Message m) = 2 ^ L.messageLen m := by
  have hrow : Fintype.card ((i : Fin k) → L.Cell i) = 2 ^ ((L.a + L.d) * k) := by
    rw [Fintype.card_pi]
    calc
      ∏ i, Fintype.card (L.Cell i) = ∏ _i : Fin k, 2 ^ (L.a + L.d) :=
        Finset.prod_congr rfl fun i _ => L.card_cell i (ha i) (hd i)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hgrid : Fintype.card (Fin m → (i : Fin k) → L.Cell i) =
      2 ^ ((L.a + L.d) * k * m) := by
    rw [Fintype.card_fun, Fintype.card_fin, hrow, ← pow_mul]
  unfold Message
  rw [Fintype.card_prod, hgrid, Fintype.card_prod, card_payloadBits, card_payloadBits,
    ← pow_add, ← pow_add, messageLen]
  congr 1
  ring

theorem rate_message (n m : ℕ) (ha : ∀ i, L.core i ≤ L.a) (hd : ∀ i, L.core i ≤ L.d) :
    Real.log (Fintype.card (L.Message m) : ℝ) / n = payloadRate n (L.messageLen m) :=
  payloadRate_log_card (L.card_message m ha hd)

def parityColumnLayout :
    ((i : Fin k) × Fin (L.d - L.core i)) ≃ Fin L.parityLen :=
  finSigmaFinEquiv

/-- Concatenate the XORs of the extra B words in column order. -/
def parityIndex {m : ℕ} (extra : Fin m → (i : Fin k) → PayloadBits (L.d - L.core i)) :
    PayloadBits L.parityLen := fun j =>
  let ij := L.parityColumnLayout.symm j
  parityWord (fun t => extra t ij.1) ij.2

@[simp] theorem parityIndex_column {m : ℕ}
    (extra : Fin m → (i : Fin k) → PayloadBits (L.d - L.core i))
    (i : Fin k) (j : Fin (L.d - L.core i)) :
    L.parityIndex extra (L.parityColumnLayout ⟨i, j⟩) = parityWord (fun t => extra t i) j := by
  exact congrArg (fun ij => parityWord (fun t => extra t ij.1) ij.2)
    (L.parityColumnLayout.symm_apply_apply ⟨i, j⟩)

/-- Recover the indicated extra B word using F and the other rows in its column. -/
def recoverExtra {m : ℕ} (t : Fin m) (i : Fin k) (F : PayloadBits L.parityLen)
    (other : {s : Fin m // s ≠ t} → PayloadBits (L.d - L.core i)) :
    PayloadBits (L.d - L.core i) :=
  recoverParityWord t (fun j => F (L.parityColumnLayout ⟨i, j⟩)) other

@[simp] theorem recoverExtra_parityIndex {m : ℕ}
    (extra : Fin m → (i : Fin k) → PayloadBits (L.d - L.core i))
    (t : Fin m) (i : Fin k) :
    L.recoverExtra t i (L.parityIndex extra) (fun s => extra s.val i) = extra t i := by
  simp only [recoverExtra, parityIndex_column]
  exact recoverParityWord_parityWord (fun s => extra s i) t

/-- Initial positions belong to F₀ and final positions belong to F₁. -/
def parityLayout (h : L.privateLen ≤ L.parityLen) :
    Fin L.commonPrefixLen ⊕ Fin L.privateLen ≃ Fin L.parityLen :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel h))

/-- Split F into F₀ and F₁, with ordered concatenation as the inverse. -/
def splitParity (h : L.privateLen ≤ L.parityLen) :
    PayloadBits L.parityLen ≃ (PayloadBits L.commonPrefixLen × PayloadBits L.privateLen) where
  toFun F := (fun i => F (L.parityLayout h (.inl i)), fun i => F (L.parityLayout h (.inr i)))
  invFun x := fun i => (L.parityLayout h).symm i |>.elim x.1 x.2
  left_inv F := by
    funext j
    obtain ⟨i | i, rfl⟩ := (L.parityLayout h).surjective j <;> simp
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp

/-- The common index contains F₀, M₁ and Q. -/
abbrev Common := PayloadBits L.commonPrefixLen × (PayloadBits L.privateLen × PayloadBits L.freshLen)

theorem card_common : Fintype.card L.Common = 2 ^ L.commonLen := by
  simp only [Common, Fintype.card_prod, card_payloadBits, ← pow_add, commonLen]
  rw [Nat.add_assoc]

/-- The transmitter X forms its private index P by XORing F₁ with M₁. -/
def privateIndex (h : L.privateLen ≤ L.parityLen) (F : PayloadBits L.parityLen)
    (M₁ : PayloadBits L.privateLen) : PayloadBits L.privateLen :=
  (L.splitParity h F).2 + M₁

def commonIndex (h : L.privateLen ≤ L.parityLen) (F : PayloadBits L.parityLen)
    (M₁ : PayloadBits L.privateLen) (Q : PayloadBits L.freshLen) : L.Common :=
  ((L.splitParity h F).1, (M₁, Q))

/-- U knows M₁ from W and recovers F₁ from P. It concatenates F₀ and F₁. -/
def decodeParity (h : L.privateLen ≤ L.parityLen) (W : L.Common)
    (P : PayloadBits L.privateLen) : PayloadBits L.parityLen :=
  (L.splitParity h).symm (W.1, P + W.2.1)

/-- The destination computes F₁ from the decoded cell data and recovers M₁. -/
def decodeFresh (h : L.privateLen ≤ L.parityLen) (F : PayloadBits L.parityLen)
    (P : PayloadBits L.privateLen) : PayloadBits L.privateLen :=
  P + (L.splitParity h F).2

private theorem xor_cancel_right {n : ℕ} (x y : PayloadBits n) : x + y + y = x := by
  funext i
  exact (by decide : ∀ a b : ZMod 2, a + b + b = a) (x i) (y i)

private theorem xor_cancel_left {n : ℕ} (x y : PayloadBits n) : x + y + x = y := by
  rw [add_comm x y, xor_cancel_right]

@[simp] theorem decodeParity_indices (h : L.privateLen ≤ L.parityLen)
    (F : PayloadBits L.parityLen) (M₁ : PayloadBits L.privateLen) (Q : PayloadBits L.freshLen) :
    L.decodeParity h (L.commonIndex h F M₁ Q) (L.privateIndex h F M₁) = F := by
  simp only [decodeParity, commonIndex, privateIndex, xor_cancel_right, Prod.mk.eta,
    Equiv.symm_apply_apply]

@[simp] theorem decodeFresh_index (h : L.privateLen ≤ L.parityLen)
    (F : PayloadBits L.parityLen) (M₁ : PayloadBits L.privateLen) :
    L.decodeFresh h F (L.privateIndex h F M₁) = M₁ := by
  simp only [decodeFresh, privateIndex, xor_cancel_left]

/-- The ideal U decoder uses the common and private indices together with
the other B words in its column. -/
theorem recoverExtra_indices (h : L.privateLen ≤ L.parityLen) {m : ℕ}
    (extra : Fin m → (i : Fin k) → PayloadBits (L.d - L.core i))
    (M₁ : PayloadBits L.privateLen) (Q : PayloadBits L.freshLen)
    (t : Fin m) (i : Fin k) :
    let F := L.parityIndex extra
    let W := L.commonIndex h F M₁ Q
    let P := L.privateIndex h F M₁
    L.recoverExtra t i (L.decodeParity h W P) (fun s => extra s.val i) = extra t i := by
  simp

end Networks.Exact.PacketLengths
