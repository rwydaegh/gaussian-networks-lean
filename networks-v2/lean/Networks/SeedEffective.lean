import Networks.SeedPlan
import Networks.SeedSound
import Networks.MatrixBound

/-! A single finite machine for each c.e. language supplies a polynomial
list and a polynomial reciprocal gap for every input length. -/

noncomputable section
namespace Networks.Seed
open MatrixBound SeedSelector SeedTableau

namespace Plan
variable (S : Plan)

theorem vars_poly : Poly fun m => (S.vars m : ℝ) := by
  simpa only [vars, bound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (Poly.const (S.B : ℝ) (Nat.cast_nonneg _)).mul
      ((Poly.natCast.add (Poly.const 1 (by norm_num))).pow S.D)

theorem time_poly : Poly fun m => (S.time m : ℝ) := by
  have one := Poly.const 1 (by norm_num)
  simpa only [time, timeBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (((Poly.const (S.c : ℝ) (Nat.cast_nonneg _)).mul
      ((Poly.natCast.add one).pow S.d)).add Poly.natCast).add one

theorem wires_poly : Poly fun m => ((S.program m).n : ℝ) := by
  obtain ⟨C,hC⟩ := wireCount_le (S.k + 1) S.State
  have h := Poly.natCast.add ((Poly.const (C : ℝ) (Nat.cast_nonneg _)).mul
    ((S.time_poly.add (Poly.const 1 (by norm_num))).pow 2))
  refine h.mono (fun _ => Nat.cast_nonneg _) ?_
  intro m
  have h' : (S.program m).n ≤ m + C * (S.time m + 1)^2 := hC m (S.time m)
  exact_mod_cast h'

/-- The size counts every occurrence, including repeated variables and signs. -/
theorem size_poly : Poly fun m => ((S.tests m).size : ℝ) := by
  have one := Poly.const 1 (by norm_num)
  have two := Poly.const 2 (by norm_num)
  have four := Poly.const 4 (by norm_num)
  have hw := S.wires_poly
  have hv := S.vars_poly
  have hl := (((Poly.natCast.add hw).add hv).add one)
  have hrows := ((hw.pow 2).add (four.mul hw)).add (four.mul (two.mul (hv.pow 3)))
  exact (hl.add ((Poly.const 73 (by norm_num)).mul hrows)).mono
    (fun _ => Nat.cast_nonneg _) (fun m => by exact_mod_cast S.size_le m)

theorem price_poly {A : ℝ} (hA : 0 ≤ A) : Poly (S.price A) :=
  (Poly.const A hA).mul ((Poly.const 5 (by norm_num)).mul
    ((S.wires_poly.add (Poly.const 1 (by norm_num))).pow 2))

end Plan

/-- All input pins are external to the uniform printed list. The real witness
uses finite positive dimension. The negative bound applies in every such size. -/
theorem effective {W : List Bool → Prop} (hW : REPred W) :
    ∃ S : Plan, ∃ A : ℝ, 0 < A ∧ ∀ m (x : Fin m → Bool),
      (W (List.ofFn x) → (S.tests m).Perfect x) ∧
      (¬ W (List.ofFn x) → (S.tests m).Gap x (S.price A m)) := by
  obtain ⟨B, D, hB, emit, hpoly, gap, hgap, htest⟩ := SeedSelector.exists_emitter hW
  obtain ⟨k, State, finite, tm, c, d, hrun, hcount⟩ :=
    exists_selectorMachine B D hpoly (fun w => (htest w).1)
  let : Fintype State := Fintype.ofFinite State
  let : DecidableEq State := Classical.typeDecidableEq _
  let S : Plan := ⟨k, State, inferInstance, inferInstance, tm, c, d, B, D, hB, hcount⟩
  let A := Real.sqrt (4 / gap)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hscale : 4 ≤ gap * A^2 := by
    rw [show A ^ 2 = 4 / gap from Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  refine ⟨S, A, hA, fun m x => ?_⟩
  have h := (htest (List.ofFn x)).2
  rw [List.length_ofFn] at h
  have hword := hrun (List.ofFn x)
  rw [List.length_ofFn] at hword
  exact SeedSound.transfer (S.program m) (S.vars m) (S.rows m) x h
    (mem_selected_iff_candidateRows tm (hcount m) x (input_lt_timeBound c d m) hword) hscale

end Networks.Seed

#print axioms Networks.Seed.effective
#print axioms Networks.Seed.Plan.size_poly
#print axioms Networks.Seed.Plan.price_poly
