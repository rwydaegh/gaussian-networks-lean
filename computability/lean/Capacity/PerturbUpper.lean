import Capacity.Reduction

/-! The upper perturbation estimate for repeated rational coefficient matrices. -/
noncomputable section
namespace Capacity
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Channel
variable (H : Channel) (k : ℕ) (M N : Matrix (Fin H.d) (Fin H.d) ℚ)

theorem lift_mul : H.lift k (M * N) = H.lift k M * H.lift k N := by
  ext i j
  obtain ⟨⟨a,u⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective i
  obtain ⟨⟨b,v⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective j
  rw [lift_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  by_cases h : u = v
  · subst v
    simp [ite_mul]
  · simp [ite_mul, h]

def liftLevels (a : Fin H.d → ℚ) (i : Fin (H.d*k)) : ℝ :=
  (a (finProdFinEquiv.symm i).1 : ℝ)

theorem lift_diagonal (a : Fin H.d → ℚ) :
    H.lift k (diagonal a) = diagonal (H.liftLevels k a) := by
  ext i j
  obtain ⟨⟨b,u⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective i
  obtain ⟨⟨c,v⟩, rfl⟩ := (finProdFinEquiv (m := H.d) (n := k)).surjective j
  rw [lift_apply, diagonal_apply, diagonal_apply]
  by_cases h : u = v
  · by_cases h' : b = c <;> simp [h, h', liftLevels]
  · simp [h]

theorem lift_gap (a : Fin H.d → ℚ) (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j)^2) :
    ∀ i j, H.liftLevels k a i ≠ H.liftLevels k a j →
      1 ≤ (H.liftLevels k a i - H.liftLevels k a j)^2 := by
  intro i j h
  unfold liftLevels at h ⊢
  norm_cast at h ⊢
  exact gap _ _ h

theorem lift_norm_le : ‖H.lift k M‖ ≤ ‖H.realLink M‖ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact H.lift_bound k M (norm_nonneg _) fun w => (H.realLink M).l2_opNorm_mulVec w

end Channel

namespace Data
variable {l : ℕ} (g : Data l)

def perturbUpperConstant : ℝ :=
  Tangent.upperConstant ((g.H 0 0).realLink g.B) ((g.H 0 0).realLink g.R)

theorem upperConstant_le (k : ℕ) :
    Tangent.upperConstant (g.lift k g.B) (g.lift k g.R) ≤ g.perturbUpperConstant := by
  have hb : ‖g.lift k g.B‖ ≤ ‖(g.H 0 0).realLink g.B‖ := Channel.lift_norm_le _ _ _
  have hr : ‖g.lift k g.R‖ ≤ ‖(g.H 0 0).realLink g.R‖ := Channel.lift_norm_le _ _ _
  unfold perturbUpperConstant Tangent.upperConstant
  dsimp only
  gcongr

theorem perturb_upper (s : ℚ) (a : Fin (l*g.m) → ℚ)
    (ha : g.A = diagonal a) (gap : ∀ i j, a i ≠ a j → 1 ≤ (a i - a j)^2)
    (hb : g.B = g.K * g.A - g.A * g.K) (hs : 0 ≤ s)
    {C : ℝ} (hc : g.perturbUpperConstant ≤ C) :
    ∀ k : ℕ, 0 < k → ∀ P, Projection P → ∃ Q, g.block k Q ∧
      g.score s k P ≤ (s:ℝ)^2 * g.blocks k Q + C * ((l*g.m*k:ℕ):ℝ) * (s:ℝ)^3 := by
  intro k _ P hP
  have hs' : 0 ≤ (s:ℝ) := by exact_mod_cast hs
  have eA : g.lift k g.A = diagonal ((g.H 0 0).liftLevels k a) := by
    rw [ha]
    exact Channel.lift_diagonal _ _ _
  have eB : g.lift k g.B = Tangent.comm (g.lift k g.K) (g.lift k g.A) := by
    unfold lift Tangent.comm
    erw [hb, Channel.lift_sub, Channel.lift_mul, Channel.lift_mul]
  have h := Tangent.perturb_upper (ι := Fin (l*g.m*k)) ((g.H 0 0).lift_gap k a gap) hP.1 hP.2
    (g.lift k g.K) (g.lift k g.R) hs'
  dsimp only at h
  erw [← eA, ← eB, Fintype.card_fin] at h
  obtain ⟨Q, hd, hi, hq, hu⟩ := h
  refine ⟨Q, ⟨⟨hd, hi⟩, hq⟩, hu.trans ?_⟩
  unfold blocks
  have := (g.upperConstant_le k).trans hc
  gcongr

theorem blocks_edge (k : ℕ) {Q : Sq (l*g.m*k)} (hq : g.block k Q) :
    g.blocks k Q = (g.lift k g.R * Q).trace +
      Tangent.frobSq (Tangent.comm Q (g.lift k g.K)) / 2 := by
  rw [blocks, Tangent.tangent_edge hq.1.1 hq.1.2]

end Data
end Capacity
