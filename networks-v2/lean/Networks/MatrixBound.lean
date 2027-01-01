import Networks.MatrixTruncateStable

/-! Polynomial envelopes for nonnegative level error coefficients. -/

noncomputable section

namespace Networks.MatrixBound

/-- A nonnegative sequence bounded by a fixed monomial in `n + 1`. -/
def Poly (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∃ (C : ℝ) (_ : 0 ≤ C) (p : ℕ), ∀ n, f n ≤ C * ((n : ℝ) + 1) ^ p

namespace Poly

variable {f g : ℕ → ℝ}

theorem nonneg (hf : Poly f) (n : ℕ) : 0 ≤ f n := hf.1 n

theorem const (a : ℝ) (ha : 0 ≤ a) : Poly (fun _ => a) :=
  ⟨fun _ => ha, a, ha, 0, fun _ => by simp⟩

theorem natCast : Poly (fun n => (n : ℝ)) :=
  ⟨fun _ => Nat.cast_nonneg _, 1, by norm_num, 1, fun n => by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨hfn, C, hC, p, hf⟩ := hf
  obtain ⟨hgn, D, hD, q, hg⟩ := hg
  refine ⟨fun n => add_nonneg (hfn n) (hgn n), C + D, add_nonneg hC hD, max p q, fun n => ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left p q)) hC
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right p q)) hD
  rw [add_mul]
  exact add_le_add ((hf n).trans hp) ((hg n).trans hq)

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨hfn, C, hC, p, hf⟩ := hf
  obtain ⟨hgn, D, hD, q, hg⟩ := hg
  refine ⟨fun n => mul_nonneg (hfn n) (hgn n), C * D, mul_nonneg hC hD, p + q, fun n => ?_⟩
  rw [pow_add]
  calc
    _ ≤ (C * ((n : ℝ) + 1) ^ p) * (D * ((n : ℝ) + 1) ^ q) :=
      mul_le_mul (hf n) (hg n) (hgn n) (by positivity)
    _ = _ := by ring

theorem pow (hf : Poly f) (m : ℕ) : Poly (fun n => f n ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using const 1 (by norm_num)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem shift (hf : Poly f) : Poly (fun n => f (n + 1)) := by
  obtain ⟨hfn, C, hC, p, hf⟩ := hf
  refine ⟨fun n => hfn (n + 1), C * 2 ^ p, by positivity, p, fun n => ?_⟩
  have hn : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ p := hf (n + 1)
    _ ≤ C * (2 * ((n : ℝ) + 1)) ^ p :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hC
    _ = _ := by rw [mul_pow, mul_assoc]

theorem mono (hg : Poly g) (hf : ∀ n, 0 ≤ f n) (hfg : ∀ n, f n ≤ g n) : Poly f := by
  obtain ⟨_, C, hC, p, hg⟩ := hg
  exact ⟨hf, C, hC, p, fun n => (hfg n).trans (hg n)⟩

end Poly

open Networks.Dove Networks.MatrixTruncate
open scoped BigOperators Matrix Matrix.Norms.Frobenius

/-- A polynomial multiple of the fixed level growth `256^(2*n)` suffices
for ambient stability, with a single constant across all assignments. -/
theorem stable_of_poly {d k : ℕ} {V J : Type} [Fintype J]
    (S : MatrixBody.System d V J) (K : Set (Fin d → ℝ))
    (point : ℕ → Fin d → ℝ) (word : ∀ n, ℕ → Word d k n)
    (hmem : ∀ i, point i ∈ K) (hunit : ∀ i j, point i j ∈ Set.Icc (0 : ℝ) 1)
    (hprefix : ∀ n i, prefixWord (word (n + 1) i) = word n i)
    (hcube : ∀ n i, InCube (word n i) (point i))
    (hk : 2 * (256 : ℝ) ^ 2 < base k) (Croot : ℝ) (hCroot : 0 ≤ Croot)
    (a : ℕ → ℝ) (ha : Poly a)
    (hassign : ∀ (N : ℕ), 0 < N → ∀ X : V → Mat N, S.Valid X →
      ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n + 1) → ℝ) (e : ℕ → ℝ),
        LevelEstimates (fun n w => ∃ i, word n i = w) f μ e ∧
          (∀ j, |(X (S.reward j)).trace / N - 2 * f 0 j| ≤ Croot * (S.defect X / N)) ∧
          |2 * (∑ w, μ 0 w) - 1| ≤ Croot * (S.defect X / N) ∧
          (∀ n, e n ≤ a n * (256 : ℝ) ^ (2 * n) * (S.defect X / N))) :
    S.Stable K := by
  obtain ⟨_, C, hC, p, ha⟩ := ha
  have hb : (2 : ℝ) < base k := lt_trans (by norm_num) hk
  refine stable_of_enumerated_words S K point word hmem hunit hprefix hcube p 256 Croot
    (C / (256 : ℝ) ^ 2) hb hk hCroot (by positivity) ?_
  intro N hN X hX
  obtain ⟨f, μ, e, hLevel, hroot, hmass, herr⟩ := hassign N hN X hX
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hη : 0 ≤ S.defect X / (N : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN₀
  refine ⟨f, μ, e, hLevel, hroot, hmass, fun n => ?_⟩
  calc
    e n ≤ _ := herr n
    _ ≤ C * ((n : ℝ) + 1) ^ p * (256 : ℝ) ^ (2 * n) * (S.defect X / N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha n) (by positivity)) hη
    _ = _ := by rw [pow_add (256 : ℝ) (2 * n) 2]; ring

end Networks.MatrixBound

#print axioms Networks.MatrixBound.Poly.add
#print axioms Networks.MatrixBound.Poly.mul
#print axioms Networks.MatrixBound.Poly.pow
#print axioms Networks.MatrixBound.Poly.shift
#print axioms Networks.MatrixBound.stable_of_poly
