import Capacity.Model
import Capacity.Halting
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The finite input given to a capacity algorithm consists of the dimension and
the four coefficient matrices, in order, with entries listed row by row. -/

namespace Capacity

open scoped Matrix.Norms.L2Operator

/-- The dimension and the row-major entries of the four channel matrices. -/
abbrev Input := ℕ × List QCode

namespace QCode

/-- Encode a rational by its numerator and positive denominator. -/
def ofRat (q : ℚ) : QCode := (q.num.toNat, (-q.num).toNat, q.den - 1)

@[simp] theorem val_ofRat (q : ℚ) : (ofRat q).val = q := by
  have hn : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  simp only [ofRat, val, ← Nat.cast_add_one, hd]
  rw [show (q.num.toNat : ℚ) - (-q.num).toNat = (q.num : ℚ) by exact_mod_cast hn]
  exact Rat.num_div_den q

end QCode

/-- The channel matrices in input order. -/
def Channel.link (H : Channel) : Fin 4 → Matrix (Fin H.d) (Fin H.d) ℚ :=
  ![H.h11, H.h12, H.h21, H.h22]

namespace Input

/-- The flat index for a matrix number, row and column. The column varies fastest. -/
def entryIndex (d : ℕ) : Fin 4 × Fin d × Fin d ≃ Fin (4 * (d * d)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 4)) finProdFinEquiv).trans finProdFinEquiv

theorem entryIndex_val {d : ℕ} (a : Fin 4) (r s : Fin d) :
    (entryIndex d (a, r, s)).val = a.val * (d * d) + r.val * d + s.val := by
  change (s.val + d * r.val) + (d * d) * a.val = _
  ac_rfl

/-- The list contains exactly the four dense square matrices. -/
def HasCorrectLength (i : Input) : Prop := i.2.length = 4 * (i.1 * i.1)

/-- Read a link matrix. Zero fills any missing coefficients on malformed inputs. -/
def matrix (i : Input) (a : Fin 4) : Matrix (Fin i.1) (Fin i.1) ℚ :=
  Matrix.of fun r s => ((i.2[(entryIndex i.1 (a, r, s)).val]?).getD (0, 0, 0)).val

/-- Decode the four links. The family promise requires a correctly sized list. -/
def channel (i : Input) : Channel :=
  ⟨i.1, i.matrix 0, i.matrix 1, i.matrix 2, i.matrix 3⟩

@[simp] theorem channel_dim (i : Input) : i.channel.d = i.1 := rfl

end Input

/-- Encode a channel into its dimension and its four matrices. -/
def Channel.encode (H : Channel) : Input :=
  (H.d, List.ofFn fun a =>
    let k := (Input.entryIndex H.d).symm a
    QCode.ofRat (H.link k.1 k.2.1 k.2.2))

@[simp] theorem Channel.encode_hasCorrectLength (H : Channel) : H.encode.HasCorrectLength := by
  simp only [Channel.encode, Input.HasCorrectLength, List.length_ofFn]

private theorem matrix_encode (H : Channel) (a : Fin 4) :
    H.encode.matrix a = H.link a := by
  apply Matrix.ext
  intro r s
  change Fin H.d at r s
  let k := Input.entryIndex H.d (a, r, s)
  change ((H.encode.2[k.val]?).getD (0, 0, 0)).val = H.link a r s
  simp only [Channel.encode, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]
  change (QCode.ofRat (H.link (((Input.entryIndex H.d).symm k).1)
    (((Input.entryIndex H.d).symm k).2.1) (((Input.entryIndex H.d).symm k).2.2))).val = _
  simp only [k, Equiv.symm_apply_apply, QCode.val_ofRat]

@[simp] theorem Input.channel_encode (H : Channel) : H.encode.channel = H := by
  cases H
  simp only [Input.channel, matrix_encode, Channel.link]
  rfl

/-- The promised family of rational channels. The `fixed` function gives the
diagonal of the second link, and `c` gives the scalar on the third link. -/
structure Family (alphabet : Finset ℚ) (w : ℕ) (fixed : ∀ d : ℕ, Fin d → ℚ)
    (c : ℚ) (i : Input) : Prop where
  length_eq : i.HasCorrectLength
  dim_pos : 0 < i.channel.d
  dim_even : Even i.channel.d
  alphabet_nonneg : ∀ q ∈ alphabet, 0 ≤ q
  positive_definite : ∀ a : Fin 4, ((i.channel.link a).map ((↑) : ℚ → ℝ)).PosDef
  op_norm_le : ∀ a : Fin 4, ‖(i.channel.link a).map ((↑) : ℚ → ℝ)‖ ≤ 2
  row_bound : ∀ (a : Fin 4) (r : Fin i.channel.d),
    (Finset.univ.filter fun s => i.channel.link a r s ≠ 0).card ≤ w
  entries : ∀ (a : Fin 4) (r s : Fin i.channel.d), i.channel.link a r s ∈ alphabet
  h11_eq : i.channel.h11 = 1
  h12_eq : i.channel.h12 = Matrix.diagonal (fixed i.channel.d)
  h21_eq : i.channel.h21 = c • 1

end Capacity
