import Capacity.SLGenerators

namespace Capacity.SOSMatrix

open Capacity.SLGenerators (SLZ)

/-- An integer matrix stored in row-major order for certificate computation. -/
structure R where
  a00 : ℤ
  a01 : ℤ
  a02 : ℤ
  a10 : ℤ
  a11 : ℤ
  a12 : ℤ
  a20 : ℤ
  a21 : ℤ
  a22 : ℤ

def mul (a b : R) : R :=
  ⟨a.a00 * b.a00 + a.a01 * b.a10 + a.a02 * b.a20,
   a.a00 * b.a01 + a.a01 * b.a11 + a.a02 * b.a21,
   a.a00 * b.a02 + a.a01 * b.a12 + a.a02 * b.a22,
   a.a10 * b.a00 + a.a11 * b.a10 + a.a12 * b.a20,
   a.a10 * b.a01 + a.a11 * b.a11 + a.a12 * b.a21,
   a.a10 * b.a02 + a.a11 * b.a12 + a.a12 * b.a22,
   a.a20 * b.a00 + a.a21 * b.a10 + a.a22 * b.a20,
   a.a20 * b.a01 + a.a21 * b.a11 + a.a22 * b.a21,
   a.a20 * b.a02 + a.a21 * b.a12 + a.a22 * b.a22⟩

instance : BEq R where
  beq a b :=
    a.a00 == b.a00 && a.a01 == b.a01 && a.a02 == b.a02 &&
    a.a10 == b.a10 && a.a11 == b.a11 && a.a12 == b.a12 &&
    a.a20 == b.a20 && a.a21 == b.a21 && a.a22 == b.a22

theorem eq_of_beq (a b : R) (h : (a == b) = true) : a = b := by
  cases a
  cases b
  simpa only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq, R.mk.injEq, and_assoc] using h

def ofSL (s : SLZ) : R :=
  ⟨s.val 0 0, s.val 0 1, s.val 0 2,
   s.val 1 0, s.val 1 1, s.val 1 2,
   s.val 2 0, s.val 2 1, s.val 2 2⟩

theorem ofSL_mul (a b : SLZ) : ofSL (a * b) = mul (ofSL a) (ofSL b) := by
  simp only [ofSL, mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]

theorem ofSL_injective : Function.Injective ofSL := by
  intro a b h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  injection h with h00 h01 h02 h10 h11 h12 h20 h21 h22
  fin_cases i <;> fin_cases j <;> assumption

end Capacity.SOSMatrix
