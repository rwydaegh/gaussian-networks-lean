import Capacity.LengthDefs
import Capacity.GaussianEnergy
import Capacity.Uniform

/-! Rounding matrix factors towards zero preserves the trace budget. -/

noncomputable section

namespace Capacity.LengthGrid
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem round_entry {n d : ℕ} {a : ℝ} (ha : |a| ≤ n) :
    ∃ x : ℝ, (∃ p q : ℕ, p ≤ n * (d+1) ∧ q ≤ n * (d+1) ∧
      x = ((p : ℝ) - q) / ((d : ℝ) + 1)) ∧
      |x| ≤ |a| ∧ |a - x| ≤ 1 / ((d : ℝ) + 1) := by
  let D : ℝ := (d : ℝ) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let m := ⌊|a| * D⌋₊
  have hm : (m : ℝ) ≤ |a| * D := Nat.floor_le (mul_nonneg (abs_nonneg _) hD.le)
  have hm' : |a| * D < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmb : m ≤ n * (d+1) := by
    have h := hm.trans (mul_le_mul_of_nonneg_right ha hD.le)
    dsimp [D] at h
    exact_mod_cast h
  let r : ℝ := (m : ℝ) / D
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hD.le
  have hrle : r ≤ |a| := (div_le_iff₀ hD).mpr hm
  have hrd : |a| - r ≤ 1 / D := by
    apply (le_div_iff₀ hD).mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  by_cases h : 0 ≤ a
  · refine ⟨r, ⟨m, 0, hmb, Nat.zero_le _, by simp [r, D]⟩, ?_, ?_⟩
    · simpa only [abs_of_nonneg hr] using hrle
    · rw [abs_of_nonneg h] at hrle hrd
      simpa only [abs_of_nonneg (sub_nonneg.mpr hrle)] using hrd
  · refine ⟨-r, ⟨0, m, Nat.zero_le _, hmb, by simp [r, D, neg_div]⟩, ?_, ?_⟩
    · simpa only [abs_neg, abs_of_nonneg hr] using hrle
    · rw [abs_of_nonpos (le_of_not_ge h)] at hrle hrd
      have hh : a - -r ≤ 0 := by linarith
      rw [abs_of_nonpos hh]
      linarith

private theorem trace_gram {n : ℕ} (X : Mat n) :
    (gram X).trace = ∑ i, ∑ j, (X i j)^2 := by
  simp [gram, Matrix.trace, Matrix.mul_apply, pow_two]

private theorem abs_entry_le {n : ℕ} {Y : Mat n}
    (htrace : (gram Y).trace ≤ (n : ℝ)/2) (i j : Fin n) : |Y i j| ≤ n := by
  rw [trace_gram] at htrace
  have hrow : (Y i j)^2 ≤ ∑ j, (Y i j)^2 :=
    Finset.single_le_sum (f := fun j => (Y i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hall : (∑ j, (Y i j)^2) ≤ ∑ i, ∑ j, (Y i j)^2 :=
    Finset.single_le_sum (f := fun i => ∑ j, (Y i j)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos i).ne'
  apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp
  rw [sq_abs]
  calc
    _ ≤ (n : ℝ)/2 := hrow.trans (hall.trans htrace)
    _ ≤ (n : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg (α := ℝ) n)]

private theorem gram_entry_error {n : ℕ} {Y X : Mat n} {δ : ℝ}
    (hy : ∀ i j, |Y i j| ≤ n) (hx : ∀ i j, |X i j| ≤ n)
    (hd : ∀ i j, |Y i j - X i j| ≤ δ) (hδ : 0 ≤ δ) (i j : Fin n) :
    |(gram Y - gram X) i j| ≤ n * (2 * n * δ) := by
  simp only [Matrix.sub_apply, gram, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin n, |Y i k * Y j k - X i k * X j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, 2 * n * δ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have he : Y i k * Y j k - X i k * X j k =
          Y i k * (Y j k - X j k) + (Y i k - X i k) * X j k := by ring
      rw [he]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul (hy i k) (hd j k) (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) n)
      have h₂ := mul_le_mul (hd i k) (hx j k) (abs_nonneg _) hδ
      linarith
    _ = _ := by simp

theorem round_covariances {e : ℝ} (he : 0 < e) :
    ∃ d : ℕ → ℕ, Computable d ∧ ∀ n (S : Mat n), S.PosSemidef →
      S.trace ≤ (n : ℝ) / 2 → ∃ X : Mat n, OnMesh (d n) X ∧
        (gram X).trace ≤ (n : ℝ) / 2 ∧ ‖S - gram X‖ ≤ e := by
  obtain ⟨C, hC⟩ := exists_nat_gt (2 / e)
  let d : ℕ → ℕ := fun n => C * (n+1)^3
  have hadd : Primrec (fun n : ℕ => n+1) := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  have hpow : Primrec (fun n : ℕ => (n+1)^3) := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Primrec.nat_mul.comp (Primrec.nat_mul.comp hadd hadd) hadd
  refine ⟨d, (Primrec.nat_mul.comp (Primrec.const C) hpow).to_comp, ?_⟩
  intro n S hS ht
  let Y : Mat n := CFC.sqrt S
  have hg : gram Y = S := Capacity.Channel.sqrt_mul_transpose_sqrt hS
  have hy : ∀ i j, |Y i j| ≤ n := abs_entry_le (by rw [hg]; exact ht)
  let X : Mat n := Matrix.of fun i j => (round_entry (d := d n) (hy i j)).choose
  have hX (i j : Fin n) := (round_entry (d := d n) (hy i j)).choose_spec
  let D : ℝ := (d n : ℝ) + 1
  let δ : ℝ := 1 / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hδ : 0 ≤ δ := by unfold δ; positivity
  refine ⟨X, fun i j => (hX i j).1, ?_, ?_⟩
  · rw [← hg, trace_gram] at ht
    rw [trace_gram]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) ht
    exact (sq_le_sq).mpr (hX i j).2.1
  · rw [← hg]
    have hbound := gram_entry_error (δ := δ) hy (fun i j => (hX i j).2.1.trans (hy i j))
      (fun i j => (hX i j).2.2) hδ
    have hC' : 2 ≤ e * (C : ℝ) := by
      have h := (div_lt_iff₀ he).mp hC
      linarith
    have hnp : (n : ℝ)^3 ≤ ((n : ℝ)+1)^3 := by gcongr; exact le_add_of_nonneg_right zero_le_one
    have heD : 2 * (n : ℝ)^3 ≤ e * D := calc
      _ ≤ 2 * ((n : ℝ)+1)^3 := mul_le_mul_of_nonneg_left hnp (by norm_num)
      _ ≤ (e * (C : ℝ)) * ((n : ℝ)+1)^3 :=
        mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ e * D := by
        dsimp [D, d]
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le
    have hsum : (n : ℝ) * (n * (2 * n * δ)) ≤ e := by
      have h := (div_le_iff₀ hD).mpr heD
      calc
        _ = 2 * (n : ℝ)^3 / D := by unfold δ; ring
        _ ≤ e := h
    apply Capacity.Uniform.schur _ he.le
    · intro i
      exact (Finset.sum_le_sum fun j _ => hbound i j).trans (by simpa using hsum)
    · intro j
      exact (Finset.sum_le_sum fun i _ => hbound i j).trans (by simpa using hsum)

end Capacity.LengthGrid
