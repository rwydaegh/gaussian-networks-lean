import Networks.MatrixObservation

/-! From the level data of one ambient matrix assignment to the support
estimate. Every depth uses the same rounded clock and the same repaired
partition for all three errors (forbidden words, transport, digits). -/
noncomputable section
namespace Networks.MatrixSample
open Matrix MatrixProgram MatrixPrinted MatrixTruncate MatrixBound MatrixAdmission
open scoped Matrix Matrix.Norms.Frobenius Classical
variable {N d k n : ℕ} {Q κ : Type}

def budget (u : ℕ → ℝ) (δ : ℝ) (n : ℕ) := u n * 256^n * δ
def total (d k : ℕ) (u v t : ℕ → ℝ) (n : ℕ) : ℝ :=
  v n * (u n)^2 + t n + (rankFactor k + digitFactor d k n * (u n)^2)

theorem total_poly {u v t : ℕ → ℝ} (hu : Poly u) (hv : Poly v) (ht : Poly t) :
    Poly (total d k u v t) :=
  ((hv.mul (hu.pow 2)).add ht).add
    ((Poly.const (rankFactor k) (by unfold rankFactor; positivity)).add
      ((digit_poly d k).mul (hu.pow 2)))

theorem total_bounds {u v t : ℕ → ℝ} (hv : Poly v) (ht : Poly t) (N n d k : ℕ) (δ : ℝ) :
    let b := total d k u v t n * 256^(2*n) * (δ^2 / N)
    v n * (budget u δ n)^2 / N ≤ b ∧
    t n * 256^(2*n) * δ^2 / N ≤ b ∧
    (rankFactor k * (2 : ℝ)^(2*n) * δ^2 + digitFactor d k n * (budget u δ n)^2) / N ≤ b := by
  dsimp only [total, budget]
  have h₀ : 0 ≤ rankFactor k := by unfold rankFactor; positivity
  have h₁ := (digit_poly d k).nonneg n
  have h₂ := hv.nonneg n
  have h₃ := ht.nonneg n
  have hpow : rankFactor k * (2 : ℝ)^(2*n) * δ^2 ≤
      rankFactor k * 256^(2*n) * δ^2 := by gcongr; norm_num
  have hp := mul_nonneg (mul_nonneg h₀ (by positivity : 0 ≤ (256:ℝ)^(2*n))) (sq_nonneg δ)
  have ha := mul_nonneg (mul_nonneg (mul_nonneg h₁ (sq_nonneg (u n)))
    (by positivity : 0 ≤ (256:ℝ)^(2*n))) (sq_nonneg δ)
  have hb := mul_nonneg (mul_nonneg (mul_nonneg h₂ (sq_nonneg (u n)))
    (by positivity : 0 ≤ (256:ℝ)^(2*n))) (sq_nonneg δ)
  have hc := mul_nonneg (mul_nonneg h₃ (by positivity : 0 ≤ (256:ℝ)^(2*n))) (sq_nonneg δ)
  have eq : (u n * 256 ^ n * δ)^2 = u n^2 * 256^(2*n) * δ^2 := by
    rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2]
  rw [eq, ← mul_div_assoc]
  refine ⟨div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩ <;>
    linarith only [hp, ha, hb, hc, hpow]

variable [Fintype Q] [Fintype κ]
variable (p : Fixed Q (Symbol d k) κ) (L : ℕ)

def Transports (u t : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (x : Point N d k Q κ), (ambient p L).Valid x →
    ∀ (c : Clock p L x) (M : ∀ n, Model p L x c n)
      (r : ∀ n, Repair (M n).model.X n (budget u (delta p L x) n)) (n : ℕ),
      (∑ w, |mass (r n) N w - 2 * ∑ a, mass (r (n+1)) N (append w a)|) ≤
        t n * 256^(2*n) * delta p L x ^ 2 / N

theorem data {g : Names d} (hd : 0 < d) {s : Seeds d k} {C : ℕ → ℝ}
    (hg : Gaps g s C) (hp : Prints p L s)
    {a : ℕ → ℝ} (ha : Decodes s a)
    {t : ℕ → ℝ} (ht : Poly t)
    (htr : Transports p L (fun n => a n * scale p L) t)
    (N : ℕ) (hN : 0 < N) (x : Point N d k Q κ) (hx : (ambient p L).Valid x) :
    let u := fun n => a n * scale p L
    let B := total d k u (coefficient s C) t
    let η := (ambient p L).defect x / (N : ℝ)
    ∃ (f : ℕ → Fin d → ℝ) (μ : ∀ n, Word d k (n+1) → ℝ) (e : ℕ → ℝ),
      LevelEstimates (fun n w => ∃ i, word k n (g i) = w) f μ e ∧
      (∀ j, |(x ((ambient p L).reward j)).trace / N - 2 * f 0 j| ≤ 262144 * η) ∧
      |2 * (∑ w, μ 0 w) - 1| ≤ 262144 * η ∧
      ∀ n, e n ≤ B n * (256 : ℝ)^(2*n) * η := by
  let δ := delta p L x
  let u := fun n => a n * scale p L
  let b := total d k u (coefficient s C) t
  obtain ⟨c, M, R, hR⟩ := MatrixRank.exists_rank_levels (Symbol.pins d k) p Symbol.types L x
    hp.positive (Symbol.valid d k) hx
  have htests (n : ℕ) : LevelTests (s n) (M n).model.X (budget u δ n) :=
    tests_of_model p L x hp ha (M n)
  let r (n : ℕ) := Classical.choice (repair_exists (htests n))
  let μ (n : ℕ) := mass (r n) N
  let f (n : ℕ) (j : Fin d) : ℝ := (R.F n j 0).trace / N
  let e (n : ℕ) : ℝ := b n * 256^(2*n) * (δ^2/N)
  have hδ : δ ^ 2 = (ambient p L).defect x := delta_sq p L x
  have hm (n : ℕ) : ∑ w, μ n w = (c.levels.E n).trace / N :=
    mass_sum_extended (M n).c (r n)
  have hbound n := total_bounds (u := u) (coefficient_poly hg) ht N n d k δ
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨f, μ, e, ?_, ?_, ?_, ?_⟩
  · constructor
    · exact fun n => mass_nonneg (r n) N
    · intro n
      rw [hm]
      exact (div_le_one hn).mpr (projection_bounds (c.levels.projection n)).2
    · exact fun n j => div_nonneg (projection_bounds (R.projection n j 0)).1 hn.le
    · exact fun n j => (div_le_one hn).mpr (projection_bounds (R.projection n j 0)).2
    · intro n
      exact (MatrixForbidden.forbidden_word_mass_le g hd (s n) (C n) (hg.gap n)
        _ _ (htests n) (r n) N hN).trans (hbound n).1
    · intro n
      exact (htr N hN x hx c M r n).trans (hbound n).2.1
    · intro n j
      exact (digit_error (htests n) (r n) N j _ _ δ (hR n j)).trans (hbound n).2.2
  · intro j
    rw [← hδ]
    exact root_error N (R.root_rank j)
  · rw [hm, ← hδ]
    apply mass_root_error hN
    exact c.root_rank.trans (by
      have h := suberror p L x
      have hh := MatrixGlobal.error_nonneg p Symbol.types L (MatrixRank.globalAssignment x)
      dsimp only [δ]
      gcongr)
  · intro n
    rw [← hδ]

end Networks.MatrixSample
#print axioms Networks.MatrixSample.data
