import Capacity.PerturbUpper
import Capacity.Lower

/-! Two-sided projection perturbation, uniform in the number of channel uses. -/
noncomputable section
namespace Capacity
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Channel
variable (H : Channel) (k : ℕ) (M N : Matrix (Fin H.d) (Fin H.d) ℚ)

theorem lift_transpose : H.lift k Mᵀ = (H.lift k M)ᵀ := by
  ext i j
  simp only [lift, of_apply, transpose_apply, eq_comm]

theorem lift_comm : H.lift k (M * N - N * M) =
    Tangent.comm (H.lift k M) (H.lift k N) := by
  rw [lift_sub, lift_mul, lift_mul, Tangent.comm]

end Channel

namespace Data
variable {l : ℕ} (g : Data l)

def perturbLowerConstant (Y : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ) : ℝ :=
  Lower.error ‖(g.H 0 0).realLink g.A‖ ‖(g.H 0 0).realLink g.B‖
    ‖(g.H 0 0).realLink g.R‖ ‖(g.H 0 0).realLink Y‖

theorem lowerConstant_le (Y : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ) (k : ℕ) :
    Lower.error ‖g.lift k g.A‖ ‖g.lift k g.B‖ ‖g.lift k g.R‖ ‖(g.H 0 0).realLink Y‖ ≤
      g.perturbLowerConstant Y := by
  have ha : ‖g.lift k g.A‖ ≤ ‖(g.H 0 0).realLink g.A‖ := Channel.lift_norm_le _ _ _
  have hb : ‖g.lift k g.B‖ ≤ ‖(g.H 0 0).realLink g.B‖ := Channel.lift_norm_le _ _ _
  have hr : ‖g.lift k g.R‖ ≤ ‖(g.H 0 0).realLink g.R‖ := Channel.lift_norm_le _ _ _
  unfold perturbLowerConstant Lower.error
  gcongr

theorem perturb_lower (s : ℚ) (Y : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ)
    (ha : g.Aᵀ = g.A) (hb : g.B = g.K * g.A - g.A * g.K)
    (hy : Yᵀ = Y) (he : g.A * Y - Y * g.A = g.Kᵀ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {C : ℝ} (hc : g.perturbLowerConstant Y ≤ C) :
    ∀ k : ℕ, 0 < k → ∀ Q, g.block k Q → ∃ P, Projection P ∧
      P.trace = Q.trace ∧
      (s:ℝ)^2 * g.blocks k Q - C * ((l*g.m*k:ℕ):ℝ) * (s:ℝ)^3 ≤ g.score s k P := by
  intro k _ Q hQ
  have hA : (g.lift k g.A)ᵀ = g.lift k g.A :=
    ((g.H 0 0).lift_transpose k g.A).symm.trans (congrArg (g.lift k) ha)
  have hY : (g.lift k Y)ᵀ = g.lift k Y :=
    ((g.H 0 0).lift_transpose k Y).symm.trans (congrArg (g.lift k) hy)
  have hB : g.lift k g.B = Tangent.comm (g.lift k g.K) (g.lift k g.A) :=
    (congrArg (g.lift k) hb).trans ((g.H 0 0).lift_comm k g.K g.A)
  have hE : Tangent.comm (g.lift k g.A) (g.lift k Y) = (g.lift k g.K)ᵀ :=
    ((g.H 0 0).lift_comm k g.A Y).symm.trans
      ((congrArg (g.lift k) he).trans ((g.H 0 0).lift_transpose k g.K))
  have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs1' : (s:ℝ) ≤ 1 := by exact_mod_cast hs1
  obtain ⟨P, hp, hi, ht, _, hu⟩ := Lower.lifted_lower hA hQ.1.1 hQ.1.2 hQ.2
    (g.lift k g.K) hY hE (g.lift k g.R) hs' hs1' ((g.H 0 0).lift_norm_le k Y)
  rw [← hB, Fintype.card_fin, add_comm _ (g.lift k g.R * Q).trace] at hu
  refine ⟨P, ⟨hp, hi⟩, ht, le_trans ?_ hu⟩
  have := (g.lowerConstant_le Y k).trans hc
  unfold blocks
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity))

/-- On equal levels the rational quotient is zero. On distinct levels this
divides the transposed coupling by the signed eigenvalue difference. -/
def direction (a : Fin (l*g.m) → ℚ) : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ :=
  Matrix.of fun i j => g.K j i / (a i - a j)

theorem direction_symm (a : Fin (l*g.m) → ℚ) (hk : g.Kᵀ = -g.K) :
    (g.direction a)ᵀ = g.direction a := by
  ext i j
  have e : g.K j i = -g.K i j := congrArg (fun M => M i j) hk
  simp only [direction, transpose_apply, of_apply, e, ← neg_sub (a i) (a j), div_neg_eq_neg_div, neg_div]

theorem direction_comm (a : Fin (l*g.m) → ℚ) (ha : g.A = diagonal a)
    (hz : ∀ i j, a i = a j → g.K i j = 0) :
    g.A * g.direction a - g.direction a * g.A = g.Kᵀ := by
  rw [ha]
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, transpose_apply,
    mul_comm (g.direction a i j), ← sub_mul]
  simp only [direction, of_apply]
  by_cases h : a i = a j
  · rw [hz j i h.symm, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr h)

def perturbConstant (a : Fin (l*g.m) → ℚ) : ℝ :=
  max g.perturbUpperConstant (g.perturbLowerConstant (g.direction a))

/-- The assumptions concern only the one-use rational data. The same constant
works for every number of uses and every perturbation scale in [0,1]. -/
theorem perturbation (s : ℚ) (a : Fin (l*g.m) → ℚ)
    (ha : g.A = diagonal a) (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j)^2)
    (hb : g.B = g.K * g.A - g.A * g.K) (hk : g.Kᵀ = -g.K)
    (hz : ∀ i j, a i = a j → g.K i j = 0)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {C : ℝ} (hc : g.perturbConstant a ≤ C) :
    g.Perturbation s C := by
  obtain ⟨hu, hl⟩ := max_le_iff.mp hc
  exact ⟨g.perturb_upper s a ha gap hb hs hu,
    g.perturb_lower s (g.direction a) (by rw [ha, diagonal_transpose]) hb
      (g.direction_symm a hk) (g.direction_comm a ha hz) hs hs1 hl⟩

end Data
end Capacity
