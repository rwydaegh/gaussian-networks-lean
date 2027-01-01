import Networks.RelayModel

/-!
A transmitter tests its prospective cumulative energy before sending
the next symbol. Once the budget is exceeded, it stays silent through
the end of the word. The test only reads the prefix through that symbol.
-/

noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {n : ℕ}

def spent (x : Space n) (t : Fin n) : ℝ :=
  ∑ s ∈ Finset.Iic t, x s ^ 2

def clip (x : Space n) : Space n :=
  WithLp.toLp 2 (fun t => if spent x t ≤ (n : ℝ) then x t else 0)

theorem clip_apply (x : Space n) (t : Fin n) :
    clip x t = if spent x t ≤ (n : ℝ) then x t else 0 := rfl

theorem clip_measurable (n : ℕ) : Measurable (@clip n) := by
  have he (s : Fin n) : Measurable (fun x : Space n => x s) :=
    (measurable_pi_apply s).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  have hs (t : Fin n) : Measurable (fun x : Space n => spent x t) :=
    Finset.measurable_fun_sum _ fun s _ => (he s).pow_const 2
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun t =>
    Measurable.ite (measurableSet_le (hs t) measurable_const) (he t) measurable_const)

private theorem energy (x : Space n) : ‖x‖ ^ 2 = ∑ t, x t ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem clip_peak (x : Space n) : ‖clip x‖ ^ 2 ≤ (n : ℝ) := by
  let S := Finset.univ.filter (fun t => spent x t ≤ (n : ℝ))
  have he : ‖clip x‖ ^ 2 = ∑ t ∈ S, x t ^ 2 := by
    rw [energy, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [clip_apply]
    split <;> simp
  rw [he]
  by_cases h : S.Nonempty
  · have hmax := (Finset.mem_filter.mp (S.max'_mem h)).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (show S ⊆ Finset.Iic (S.max' h) from fun t ht =>
        Finset.mem_Iic.mpr (Finset.le_max' S t ht))
      (fun _ _ _ => sq_nonneg _)).trans hmax
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact Nat.cast_nonneg _

theorem clip_eq {x : Space n} (hx : ‖x‖ ^ 2 ≤ (n : ℝ)) : clip x = x := by
  rw [energy] at hx
  ext t
  exact ite_eq_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.Iic t)) (fun _ _ _ => sq_nonneg _)).trans hx)

theorem clip_congr {x y : Space n} (t : Fin n) (h : ∀ s ≤ t, x s = y s) :
    clip x t = clip y t := by
  have he : spent x t = spent y t :=
    Finset.sum_congr rfl fun s hs => congrArg (· ^ 2) (h s (Finset.mem_Iic.mp hs))
  rw [clip_apply, clip_apply, he, h t le_rfl]

theorem clip_strict {f : Space n → Space n}
    (hf : ∀ (t : Fin n) (x y : Space n), (∀ s < t, x s = y s) → f x t = f y t)
    (t : Fin n) (x y : Space n) (h : ∀ s < t, x s = y s) :
    clip (f x) t = clip (f y) t :=
  clip_congr t fun s hs => hf s x y fun u hu => h u (hu.trans_le hs)

end Networks.Enum
