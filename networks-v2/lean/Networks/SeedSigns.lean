import Networks.SeedSignsMatrix
import NativeRevisionOperatorActive
import NativeRowSyntax
import Mathlib.Data.List.GetD

/-! The operator promise for the literal BCS output implies the real signed-test promise. -/

namespace Networks.SeedSigns

open Matrix
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius MatrixOrder
open Papers.LowTotalDegree.BCSHalting
open SlofstraSixRows BaseRestrictionGap
open HaltingLCS.ConcreteBaseLayout HaltingLCS.ExplicitCompiler HaltingLCS.NativeRowSyntax
open HaltingLCS.NativeRevisionOperator
open Capacity.ComplexGames (realify)

noncomputable section

private abbrev CMat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private abbrev RowIndex (rows : List Triple) := Fin (baseArray rows).size

private def rowAt (rows : List Triple) (i : RowIndex rows) : Triple := rows.getD i.val default

private theorem rowAt_mem (rows : List Triple) (i : RowIndex rows) : rowAt rows i ∈ rows := by
  have hi : i.val < rows.length := by simpa only [baseArray_size] using i.isLt
  rw [rowAt, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem exists_rowAt {rows : List Triple} {row : Triple} (h : row ∈ rows) :
    ∃ i : RowIndex rows, rowAt rows i = row := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  refine ⟨⟨i, by simpa only [baseArray_size] using hi⟩, ?_⟩
  simpa only [rowAt, List.getD_eq_getElem _ _ hi] using he

private theorem varAt_val (rows : List Triple) (B : ℕ) (fit : Fits (baseArray rows) B)
    (i : RowIndex rows) (t : Fin 3) :
    (varAt (baseArray rows) B fit i t).val =
      ![(rowAt rows i).1, (rowAt rows i).2.1, (rowAt rows i).2.2.1] t := by
  change boardVar ((baseArray rows).getD i.val default) t.val = _
  rw [baseArray_getD]
  fin_cases t <;> rfl

private theorem rowAt_eq_slots (rows : List Triple) (B : ℕ) (fit : Fits (baseArray rows) B)
    (sorted : Sorted (baseArray rows)) (i : RowIndex rows) :
    rowAt rows i = ((varAt (baseArray rows) B fit i 0).val,
      (varAt (baseArray rows) B fit i 1).val, (varAt (baseArray rows) B fit i 2).val,
      (layout (baseArray rows) B fit sorted).rhs i) := by
  rw [varAt_val, varAt_val, varAt_val]
  change rowAt rows i = ((rowAt rows i).1, (rowAt rows i).2.1, (rowAt rows i).2.2.1,
    ((baseArray rows).getD i.val default).rhs)
  rw [baseArray_getD]
  rfl

private theorem varAt_mem {out : Array BaseRow} {B : ℕ} (fit : Fits out B)
    (sorted : Sorted out) (i : Fin out.size) (j : Fin 3) :
    varAt out B fit i j ∈ (layout out B fit sorted).support i :=
  Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

private theorem operator_product {out : Array BaseRow} {B d : ℕ} (fit : Fits out B)
    (sorted : Sorted out) (A : BaseGame.OperatorSolution (layout out B fit sorted) d)
    (i : Fin out.size) :
    A.reflection (varAt out B fit i 0) * A.reflection (varAt out B fit i 1) *
      A.reflection (varAt out B fit i 2) =
        if (layout out B fit sorted).rhs i then -1 else 1 := by
  let e := rowEmbedding out B fit sorted i
  let slots : List (Fin B) := [e 0, e 1, e 2]
  have hs : (layout out B fit sorted).support i = slots.toFinset := by
    ext j
    change (j ∈ Finset.univ.map e) ↔ j ∈ slots.toFinset
    rw [Finset.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨t, _, rfl⟩
      fin_cases t <;> simp [slots]
    · simp only [slots, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl)
      all_goals exact ⟨_, Finset.mem_univ _, rfl⟩
  have hn : slots.Nodup := by
    simp [slots, e.injective.eq_iff]
  have heq (s : Finset (Fin B)) (hcomm : (s : Set (Fin B)).Pairwise
      (fun j k => Commute (A.reflection j) (A.reflection k))) (he : s = slots.toFinset) :
      s.noncommProd A.reflection hcomm =
        A.reflection (e 0) * A.reflection (e 1) * A.reflection (e 2) := by
    subst s
    rw [Finset.noncommProd_toFinset _ _ _ hn]
    simp [slots, mul_assoc]
  have hp := (heq _ (fun j hj k hk _ => A.rowCommute i j hj k hk) hs).symm.trans
    (A.rowProduct i)
  cases h : (layout out B fit sorted).rhs i <;>
    simpa [slots, e, rowEmbedding, BaseSpectral.sign, h, mul_assoc] using hp

private theorem complete {rows : List Triple} {B : ℕ} (fit : Fits (baseArray rows) B)
    (sorted : Sorted (baseArray rows)) {d : ℕ} (hd : 0 < d)
    (A : BaseGame.OperatorSolution (layout (baseArray rows) B fit sorted) d) :
    ∃ N, 0 < N ∧ ∃ P : ℕ → Mat N, (∀ j, Capacity.Edge.IsProjection (P j)) ∧
      ∀ row ∈ rows, ∀ t, defects P row t = 0 := by
  let R (j : ℕ) : CMat d := if h : j < B then A.reflection ⟨j, h⟩ else 1
  let P (j : ℕ) : Mat (d + d) := projection (realify d (R j))
  have hat (j : Fin B) : R j.val = A.reflection j := by simp [R, j.isLt]
  refine ⟨d + d, Nat.add_pos_left hd d, P, ?_, ?_⟩
  · intro j
    apply realify_projection
    · by_cases hj : j < B
      · simpa only [R, dite_eq_left hj, Matrix.star_eq_conjTranspose] using A.selfAdjoint ⟨j, hj⟩
      · simp [R, hj]
    · by_cases hj : j < B
      · simpa only [R, dite_eq_left hj] using A.involutive ⟨j, hj⟩
      · simp [R, hj]
  · intro row hrow t
    obtain ⟨i, rfl⟩ := exists_rowAt hrow
    let v := varAt (baseArray rows) B fit i
    let b := (layout (baseArray rows) B fit sorted).rhs i
    have hcomm (s t : Fin 3) : A.reflection (v s) * A.reflection (v t) =
        A.reflection (v t) * A.reflection (v s) :=
      (A.rowCommute i _ (varAt_mem fit sorted i s) _ (varAt_mem fit sorted i t)).eq
    have hp : A.reflection (v 0) * A.reflection (v 1) * A.reflection (v 2) =
        if b then -1 else 1 := operator_product fit sorted A i
    have hkk : R (v 2).val * R (v 2).val = 1 := by rw [hat, A.involutive]
    rw [rowAt_eq_slots rows B fit sorted i]
    change defects P ((v 0).val, (v 1).val, (v 2).val, b) t = 0
    exact defects_realify_zero R _ _ _ b hkk (by simpa only [hat] using hp)
      (by simpa only [hat] using hcomm 0 1) (by simpa only [hat] using hcomm 0 2)
      (by simpa only [hat] using hcomm 1 2) t

private theorem normalizedHS2_eq_norm {N : ℕ} (A : CMat N) : normalizedHS2 A = ‖A‖ ^ 2 / N := by
  have hA : 0 ≤ (Matrix.trace (Aᴴ * A)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  rw [normalizedHS2, Fintype.card_fin, frobenius_eq_sqrt_trace, Real.sq_sqrt hA]

private theorem rowDefect_eq_real {N : ℕ} {V : Type} (P : ℕ → Mat N)
    (hP : ∀ j, Capacity.Edge.IsProjection (P j)) (name : V → ℕ) (v : Fin 3 → V) (b : Bool) :
    rowDefect (fun j => complexReflection (P (name j)) (hP (name j))) v b =
      (∑ t, ‖defects P (name (v 0), name (v 1), name (v 2), b) t‖ ^ 2) / N := by
  let a := reflection (P (name (v 0)))
  let c := reflection (P (name (v 1)))
  let e := reflection (P (name (v 2)))
  let f := complexify N
  let E := complexReflection (P (name (v 2))) (hP (name (v 2)))
  have he : f e * f e = 1 := by rw [← map_mul, reflection_mul_self (hP _), map_one]
  have hsign : f a * f c * f e - (if b then -1 else 1) =
      (f a * f c - (if b then -f e else f e)) * f e := by
    cases b <;> simp [Matrix.sub_mul, Matrix.add_mul, he]
  have hmap (X : Mat N) : normalizedHS2 (f X) = ‖X‖ ^ 2 / N := by
    rw [normalizedHS2_eq_norm, complexify_norm_sq]
  have hsign_map : f a * f c - (if b then -f e else f e) =
      f (a * c - (if b then -e else e)) := by
    cases b <;> simp
  rw [rowDefect_matrix]
  change normalizedHS2 (f a * f c * f e - (if b then -1 else 1)) +
    normalizedHS2 (f a * f c - f c * f a) + normalizedHS2 (f a * f e - f e * f a) +
    normalizedHS2 (f c * f e - f e * f c) = _
  have hfirst : normalizedHS2 (f a * f c * f e - (if b then -1 else 1)) =
      ‖a * c - (if b then -e else e)‖ ^ 2 / N := by
    rw [hsign, hsign_map, normalizedHS2_eq_norm]
    rw [show f e = (E : CMat N) from rfl, frobenius_mul_unitary, complexify_norm_sq]
  rw [hfirst]
  simp only [← map_mul, ← map_sub, hmap]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ‖a * c - (if b then -e else e)‖ ^ 2 / N + ‖a * c - c * a‖ ^ 2 / N +
    ‖a * e - e * a‖ ^ 2 / N + ‖c * e - e * c‖ ^ 2 / N =
      (‖a * c - (if b then -e else e)‖ ^ 2 + (‖a * c - c * a‖ ^ 2 +
        (‖a * e - e * a‖ ^ 2 + ‖c * e - e * c‖ ^ 2))) / N
  ring

/-- Transfer the exact output list without changing row order, signs, or multiplicities. -/
theorem promise_of_operator {rows : List Triple} {gap : ℝ} {ok : Prop}
    (h : OperatorPromise (baseArray rows) gap ok) : Promise rows gap ok := by
  classical
  obtain ⟨B, fit, sorted, hrows, hyes, hno⟩ := h
  let _ : Nonempty (RowIndex rows) := hrows
  constructor
  · intro hok
    obtain ⟨d, hd, ⟨A⟩⟩ := hyes hok
    exact complete fit sorted hd A
  · intro hnot N hN P hP
    let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    let Z (v : Fin B) : U (Fin N) := complexReflection (P v.val) (hP v.val)
    have hz (v : Fin B) : Z v * Z v = 1 := complexReflection_involutive _ _
    have hmean := hno hnot (Fin N) Z hz
    have hr (i : RowIndex rows) :
        rowDefect Z (varAt (baseArray rows) B fit i) ((layout (baseArray rows) B fit sorted).rhs i) =
          (∑ t, ‖defects P (rowAt rows i) t‖ ^ 2) / N := by
      rw [rowAt_eq_slots rows B fit sorted i]
      exact rowDefect_eq_real P hP Fin.val _ _
    simp only [hr] at hmean
    obtain ⟨i, t, ht⟩ := exists_defect_of_mean hN (rowAt rows) P gap hmean
    exact ⟨rowAt rows i, rowAt_mem rows i, t, ht⟩

end

end Networks.SeedSigns
