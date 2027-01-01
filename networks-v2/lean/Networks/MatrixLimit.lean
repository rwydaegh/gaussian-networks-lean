import Networks.MatrixRecipe

/-! Simultaneous convergence from finite witnesses, allowing different
amplification divisors at every truncation depth. -/

noncomputable section
namespace Networks.MatrixSample
open MatrixLowerClock MatrixAdmission Filter
open scoped Matrix Topology

variable {d k : ℕ} {V J : Type} [Fintype J]

/-- At every truncation one may choose the divisors afresh. -/
def FiniteWitnesses (S : MatrixBody.System d V J) (k : ℕ) (x : Fin d → ℕ → Bool)
    (C : ℝ) : Prop :=
  ∀ B : ℕ, ∃ (a : ℕ → ℕ) (r : ClockRankPlan d k x a B)
    (X : V → Dove.Mat r.ambient), 0 < r.ambient ∧ S.Valid X ∧
    S.defect X ≤ C * r.h ∧ ∀ j, (X (S.reward j)).trace = (r.root j : ℝ)

theorem approaches_of_witnesses (S : MatrixBody.System d V J) (x : Fin d → ℕ → Bool)
    (C : ℝ) (hC : 0 ≤ C) (hk : 0 < k) (h : FiniteWitnesses S k x C) :
    S.Approaches (fun j => streamValue (x j)) := by
  intro ε hε
  obtain ⟨q,hq⟩ := clockRankPlans_tendsto d k x (fun _ => 1) hk (fun _ => by decide)
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₁ : ∀ᶠ B : ℕ in atTop, C * (1/2 : ℝ)^B < ε :=
    (show Tendsto (fun B : ℕ => C * (1/2 : ℝ)^B) atTop (𝓝 0) by
      simpa using hg.const_mul C).eventually (gt_mem_nhds hε)
  have h₂ : ∀ᶠ B : ℕ in atTop, (1/2 : ℝ)^B < ε/3 :=
    hg.eventually (gt_mem_nhds (by positivity))
  have h₃ : ∀ᶠ B : ℕ in atTop, ∀ j, |((q B).root j : ℝ) / (q B).ambient -
      streamValue (x j)| < ε/3 := by
    refine eventually_all.mpr fun j => ?_
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hq j) (ε/3) (by positivity))
  obtain ⟨B,h₁,h₂,h₃⟩ := (h₁.and (h₂.and h₃)).exists
  obtain ⟨a,r,X,hpos,hX,hdef,hroot⟩ := h B
  refine ⟨r.ambient,hpos,X,hX,?_,?_⟩
  · have hpos' : (0:ℝ) < r.ambient := by exact_mod_cast hpos
    have hu := mul_le_mul_of_nonneg_left r.terminal_fraction_le hC
    rw [← mul_div_assoc] at hu
    exact hdef.trans ((div_le_iff₀ hpos').mp (hu.trans h₁.le))
  · intro j
    rw [hroot]
    have hr := r.root_error j
    have ht := (q B).root_error j
    rw [r.root_prefix j] at hr
    rw [(q B).root_prefix j] at ht
    have hl := h₃ j
    rw [abs_le] at hr ht ⊢
    rw [abs_lt] at hl
    constructor <;> linarith

theorem approaches_point (S : MatrixBody.System d V J) (g : Names d)
    (hg : ∀ i j, (g i j).val ∈ Set.Icc (0:ℚ) 1) (hk : 0 < k)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, FiniteWitnesses S k (fun j => bits (g i j)) C) :
    ∀ i, S.Approaches (fun j => ((g i j).val : ℝ)) := by
  intro i
  have hh := approaches_of_witnesses S _ C hC hk (h i)
  simpa only [stream_eq _ (hg i _)] using hh

end Networks.MatrixSample
#print axioms Networks.MatrixSample.approaches_of_witnesses
