import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-! Coarse-graining real POVMs preserves the total mass and groups the winning pairs. -/

namespace Capacity.LIN

open Finset Matrix BigOperators
open scoped Matrix

/-- Sum the POVM entries of the answers that map to a common label. -/
noncomputable def coarse {k : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : Fin 16 → X) (A : Fin 16 → Matrix (Fin k) (Fin k) ℝ) (x : X) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = x), A a

theorem coarse_pos {k : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : Fin 16 → X) (A : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∀ a, (A a).PosSemidef) (x : X) : (coarse f A x).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => ha a

theorem coarse_total {k : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : Fin 16 → X) (A : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∑ a, A a = 1) : ∑ x, coarse f A x = 1 :=
  (Finset.sum_fiberwise Finset.univ f A).trans ha

private theorem trace_sum_product {k : ℕ} {s t : Finset (Fin 16)}
    (A B : Fin 16 → Matrix (Fin k) (Fin k) ℝ) :
    ∑ ab ∈ s ×ˢ t, (A ab.1 * B ab.2).trace =
      ((∑ a ∈ s, A a) * (∑ b ∈ t, B b)).trace := by
  rw [Finset.sum_product]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]

private theorem coarse_win {k : ℕ} {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : Fin 16 → X) (g : Fin 16 → Y) (A B : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (p : X → Y → Bool) :
    (∑ ab : Fin 16 × Fin 16,
      if p (f ab.1) (g ab.2) then (A ab.1 * B ab.2).trace else 0) =
      ∑ x, ∑ y, if p x y then (coarse f A x * coarse g B y).trace else 0 := by
  let label (ab : Fin 16 × Fin 16) := (f ab.1, g ab.2)
  let mass (ab : Fin 16 × Fin 16) := (A ab.1 * B ab.2).trace
  change (∑ ab, if p (label ab).1 (label ab).2 then mass ab else 0) = _
  rw [← Finset.sum_fiberwise Finset.univ label
    (fun ab => if p (label ab).1 (label ab).2 then mass ab else 0), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc
    _ = ∑ ab ∈ Finset.univ.filter (fun ab => label ab = (x, y)),
        if p x y then mass ab else 0 := by
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [(Finset.mem_filter.mp hab).2]
    _ = _ := by
      have hfiber : Finset.univ.filter (fun ab => label ab = (x, y)) =
          (Finset.univ.filter (fun a => f a = x)) ×ˢ
            (Finset.univ.filter (fun b => g b = y)) := by
        ext ab
        simp [label, Finset.mem_product]
      rw [hfiber]
      cases p x y
      · simp
      · simpa only [Bool.coe_true, ite_true, mass, coarse] using
          trace_sum_product (s := Finset.univ.filter (fun a => f a = x))
            (t := Finset.univ.filter (fun b => g b = y)) A B

/-- Losing trace mass is the dimension minus the coarse-grained winning trace mass. -/
theorem coarse_loss {k : ℕ} {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : Fin 16 → X) (g : Fin 16 → Y) (A B : Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (ha : ∑ a, A a = 1) (hb : ∑ b, B b = 1) (p : X → Y → Bool) :
    (∑ ab ∈ Finset.univ.filter (fun ab : Fin 16 × Fin 16 => p (f ab.1) (g ab.2) = false),
        (A ab.1 * B ab.2).trace) =
      (k : ℝ) - ∑ x, ∑ y, if p x y then (coarse f A x * coarse g B y).trace else 0 := by
  rw [← coarse_win f g A B p, Finset.sum_filter]
  apply eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ ab : Fin 16 × Fin 16, (A ab.1 * B ab.2).trace := by
      refine Finset.sum_congr rfl fun ab _ => ?_
      cases p (f ab.1) (g ab.2) <;> simp
    _ = (k : ℝ) := by
      rw [← Finset.univ_product_univ, trace_sum_product A B, ha, hb, one_mul,
        Matrix.trace_one, Fintype.card_fin]

end Capacity.LIN
