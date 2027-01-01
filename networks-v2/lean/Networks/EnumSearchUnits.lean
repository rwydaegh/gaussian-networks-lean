import Networks.EnumSearch

/-!
Changing units in a lower enumeration. The output algorithm works for all
encoded inputs and uses one lower name of the fixed conversion factor.
-/

namespace Networks.Enum

open Capacity Filter
open scoped Topology

variable {γ : Type*}

def StreamAt (f : γ × ℕ → QCode) (p : γ) (x : ℝ) : Prop :=
  Monotone (fun j => ((f (p,j)).val : ℝ)) ∧
    IsLUB (Set.range fun j => ((f (p,j)).val : ℝ)) x

theorem StreamAt.tendsto {f : γ × ℕ → QCode} {p : γ} {x : ℝ}
    (h : StreamAt f p x) : Tendsto (fun j => ((f (p,j)).val : ℝ)) atTop (𝓝 x) :=
  tendsto_atTop_isLUB h.1 h.2

private def nonnegCode (q : QCode) : QCode :=
  cond (decide (q.val < QCode.val (0,0,0))) (0,0,0) q

private theorem nonnegCode_comp : Computable nonnegCode :=
  Computable.cond (QCode.lt_comp.comp Computable.id (Computable.const (0,0,0)))
    (Computable.const (0,0,0)) Computable.id

private theorem nonnegCode_val (q : QCode) :
    ((nonnegCode q).val : ℝ) = max (q.val : ℝ) 0 := by
  have he : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
  by_cases h : q.val < 0
  · simp [nonnegCode,he,h,max_eq_right (show (q.val : ℝ) ≤ 0 by exact_mod_cast h.le)]
  · simp [nonnegCode,he,h,max_eq_left (show (0 : ℝ) ≤ q.val by exact_mod_cast le_of_not_gt h)]

variable [Primcodable γ] {f : γ × ℕ → QCode}

/-- Positive-part clipping guarantees monotonicity even when both input
streams start below zero. -/
theorem uniform_scale_stream (hf : Computable f) {y : ℝ} (hy : 0 ≤ y) (hly : LeftCE y) :
    ∃ g : γ × ℕ → QCode, Computable g ∧
      ∀ p : γ, ∀ x : ℝ, 0 ≤ x → StreamAt f p x → StreamAt g p (x * y) := by
  obtain ⟨q,hq,hqm,hqs⟩ := hly
  let g (u : γ × ℕ) := QCode.mul (nonnegCode (f u)) (nonnegCode (q u.2))
  refine ⟨g,QCode.mul_comp.comp (nonnegCode_comp.comp hf)
    (nonnegCode_comp.comp (hq.comp Computable.snd)),?_⟩
  intro p x hx hs
  have hval (j : ℕ) : ((g (p,j)).val : ℝ) =
      max ((f (p,j)).val : ℝ) 0 * max ((q j).val : ℝ) 0 := by
    simp only [g,QCode.val_mul,Rat.cast_mul,nonnegCode_val]
  have hm : Monotone fun j => ((g (p,j)).val : ℝ) := by
    intro i j hij
    simp only [hval]
    exact mul_le_mul (max_le_max (hs.1 hij) le_rfl) (max_le_max (hqm hij) le_rfl)
      (le_max_right _ _) (le_max_right _ _)
  have h₁ := hs.tendsto.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h₂ := (tendsto_atTop_isLUB hqm hqs).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left hx] at h₁
  rw [max_eq_left hy] at h₂
  exact ⟨hm,isLUB_of_tendsto_atTop hm
    ((h₁.mul h₂).congr' (Eventually.of_forall fun j => (hval j).symm))⟩

theorem uniform_nats_of_bits (hf : Computable f) :
    ∃ g : γ × ℕ → QCode, Computable g ∧
      ∀ p : γ, ∀ C : ℝ, 0 ≤ C → StreamAt f p (C / Real.log 2) → StreamAt g p C := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g,hg,hs⟩ := uniform_scale_stream hf hp.le
    (Range.leftCE_of_computable IsComputableReal.log_two)
  refine ⟨g,hg,?_⟩
  intro p C hC h
  simpa only [div_mul_cancel₀ _ hp.ne'] using hs p _ (div_nonneg hC hp.le) h

theorem uniform_bits_of_nats (hf : Computable f) :
    ∃ g : γ × ℕ → QCode, Computable g ∧
      ∀ p : γ, ∀ C : ℝ, 0 ≤ C → StreamAt f p C → StreamAt g p (C / Real.log 2) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨g,hg,hs⟩ := uniform_scale_stream hf (inv_nonneg.mpr hp.le)
    (Range.leftCE_of_computable (IsComputableReal.log_two.inv_of_pos hp))
  exact ⟨g,hg,fun p C hC h => by rw [div_eq_mul_inv]; exact hs p C hC h⟩

end Networks.Enum
