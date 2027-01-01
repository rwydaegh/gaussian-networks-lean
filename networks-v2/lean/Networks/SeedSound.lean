import Networks.SeedRows
import Networks.SeedSignsMatrix

/-! A circuit output multiplies its selected test on the right. Once that
wire approximates its correct value, exposing a true test costs twice the
wire error. Completeness and soundness both use the same finite row list. -/

noncomputable section
namespace Networks.SeedSound
open MatrixClock SeedCircuit SeedRows SeedSigns
open scoped Matrix

variable {N m : ℕ}

section
open scoped Matrix.Norms.L2Operator
private theorem reflect_contraction {X : SeedSigns.Mat N} (h : Capacity.Edge.IsProjection X) :
    MatrixClock.Contraction (reflection X) := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (reflection X)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, reflection_transpose h,
    reflection_mul_self h] at hh
  have h₁ : ‖(1 : SeedSigns.Mat N)‖ ≤ 1 := contraction_one
  change ‖reflection X‖ ≤ 1
  nlinarith [norm_nonneg (reflection X)]
end

open scoped Matrix.Norms.Frobenius

private theorem product_bound (P : ℕ → SeedSigns.Mat N)
    (hp : ∀ i, Capacity.Edge.IsProjection (P i)) (r : Triple) (t : Fin 4)
    (X : SeedSigns.Mat N) :
    ‖defects P r t * X‖ ≤ 2 * ‖X‖ := by
  have h (i) := reflect_contraction (hp i)
  have both (i j) : ‖reflection (P i) * reflection (P j) * X‖ ≤ ‖X‖ :=
    mul_left_le ((h i).mul (h j)) _
  rcases r with ⟨i,j,k,b⟩
  have hs : ‖(if b then -reflection (P k) else reflection (P k)) * X‖ ≤ ‖X‖ := by
    cases b <;> simpa using mul_left_le (h k) X
  have pair {A B : SeedSigns.Mat N} (hA : ‖A * X‖ ≤ ‖X‖) (hB : ‖B * X‖ ≤ ‖X‖) :
      ‖(A - B) * X‖ ≤ 2 * ‖X‖ := by
    rw [sub_mul, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hA hB)
  fin_cases t
  · exact pair (both i j) hs
  · exact pair (both i j) (both j i)
  · exact pair (both i k) (both k i)
  · exact pair (both j k) (both k j)

variable (C : Circuit m) (l : ℕ) (rows : List (Candidate C.n l))

/-- Error of an individual active sign equation in the original matrix dimension. -/
theorem active_bound (x : Fin m → Bool) (Z : Slots m C.n l → SeedSigns.Mat N)
    (hZ : ∀ i, Capacity.Edge.IsProjection (Z i))
    {r : Candidate C.n l} (hr : r ∈ rows) (ht : C.eval x r.out = true) (t : Fin 4) :
    ‖defects (signAssignment Z) r.triple t‖ ≤
      (5 * ((C.n : ℝ) + 1)^2) * Real.sqrt ((compile C l rows).loss x Z) := by
  let e := Real.sqrt ((compile C l rows).loss x Z)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hcomm (i j : Fin C.n) : ‖wireAssignment Z i * wireAssignment Z j -
      wireAssignment Z j * wireAssignment Z i‖ ≤ 2 * e :=
    (norm_comm_le C l rows x Z i j).trans (by change e ≤ 2 * e; linarith)
  have hw := C.eval_error_uniform x (wireAssignment Z) (fun i => hZ _)
    (mul_nonneg (by norm_num) he) hcomm (norm_residual_le C l rows x Z) r.out
  simp only [ht, ↓reduceIte] at hw
  rw [norm_sub_rev] at hw
  let D := defects (signAssignment Z) r.triple t
  let O := wireAssignment Z r.out
  have hb : ‖D * (1 - O)‖ ≤ 2 * (((C.n : ℝ) + 1)^2 * (2 * e)) :=
    (product_bound _ (signAssignment_projection Z hZ) _ _ _).trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))
  have ha : ‖D * O‖ ≤ e := norm_sign_le C l rows x Z hr t
  change ‖D‖ ≤ (5 * ((C.n : ℝ) + 1)^2) * e
  calc
    ‖D‖ = ‖D * O + D * (1 - O)‖ := by rw [mul_sub, mul_one]; abel_nf
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add ha hb).trans (by
      have h : (1 : ℝ) ≤ ((C.n : ℝ) + 1)^2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) C.n]
      nlinarith only [mul_le_mul_of_nonneg_right h he]))

/-- The selected word-test rows are exactly the members of the operator promise.
No assumption on nonselected rows or on the number of repeated rows is needed. -/
theorem transfer (x : Fin m → Bool) {ok : Prop} {selected : List Triple} {gap : ℝ}
    (h : Promise selected gap ok)
    (hs : ∀ z, z ∈ selected ↔ ∃ r ∈ rows, r.triple = z ∧ C.eval x r.out = true)
    {A : ℝ} (hA : 4 ≤ gap * A ^ 2) :
    (ok → (compile C l rows).Perfect x) ∧
    (¬ ok → (compile C l rows).Gap x (A * (5 * ((C.n : ℝ) + 1)^2))) := by
  constructor
  · intro hy
    obtain ⟨k, hk, P, hp, hall⟩ := h.complete hy
    exact perfect_of C l rows x hk P hp fun r hr ht =>
      hall _ ((hs _).mpr ⟨r, hr, rfl, ht⟩)
  · intro hn k hk Z hZ
    obtain ⟨z, hz, t, ht⟩ := h.sound hn k hk (signAssignment Z)
      (signAssignment_projection Z hZ)
    obtain ⟨r, hr, rfl, hw⟩ := (hs z).mp hz
    have hu := ht.trans (pow_le_pow_left₀ (norm_nonneg _)
      (active_bound C l rows x Z hZ hr hw t) 2)
    rw [mul_pow _ (Real.sqrt _), Real.sq_sqrt (loss_nonneg _ _ _)] at hu
    calc
      (k : ℝ) ≤ A^2 * (gap * k / 4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) k)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (by ring)

end Networks.SeedSound

#print axioms Networks.SeedSound.transfer
