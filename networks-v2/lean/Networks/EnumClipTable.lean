import Networks.EnumClip

/-!
For finite rational tables the energy test can use rational arithmetic.
The results commute with embedding into the real channel and preserve
the dependence on the available history.
-/

namespace Networks.Enum

open Letters.Channel

variable {n : ℕ}

def clipRat (x : Fin n → ℚ) (t : Fin n) : ℚ :=
  if (∑ s ∈ Finset.Iic t, x s ^ 2) ≤ (n : ℚ) then x t else 0

noncomputable def realWord (x : Fin n → ℚ) : Space n :=
  WithLp.toLp 2 (fun t => (x t : ℝ))

theorem clip_realWord (x : Fin n → ℚ) : clip (realWord x) = realWord (clipRat x) := by
  ext t
  have he : spent (realWord x) t ≤ (n : ℝ) ↔
      (∑ s ∈ Finset.Iic t, x s ^ 2) ≤ (n : ℚ) := by
    change (∑ s ∈ Finset.Iic t, (x s : ℝ) ^ 2) ≤ (n : ℝ) ↔ _
    exact_mod_cast Iff.rfl
  rw [clip_apply]
  change (if _ then (x t : ℝ) else 0) = (clipRat x t : ℝ)
  simp [clipRat, he]
  split <;> simp_all

theorem clipRat_peak (x : Fin n → ℚ) : (∑ t, clipRat x t ^ 2) ≤ (n : ℚ) := by
  have h := clip_peak (realWord x)
  rw [clip_realWord] at h
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h
  change (∑ t, (clipRat x t : ℝ) ^ 2) ≤ (n : ℝ) at h
  exact_mod_cast h

theorem clipRat_eq {x : Fin n → ℚ} (hx : (∑ t, x t ^ 2) ≤ (n : ℚ)) :
    clipRat x = x := by
  funext t
  exact ite_eq_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.Iic t)) (fun _ _ _ => sq_nonneg _)).trans hx)

theorem clipRat_congr {x y : Fin n → ℚ} (t : Fin n) (h : ∀ s ≤ t, x s = y s) :
    clipRat x t = clipRat y t := by
  have he : (∑ s ∈ Finset.Iic t, x s ^ 2) = ∑ s ∈ Finset.Iic t, y s ^ 2 :=
    Finset.sum_congr rfl fun s hs => congrArg (· ^ 2) (h s (Finset.mem_Iic.mp hs))
  rw [clipRat, clipRat, he, h t le_rfl]

theorem clipRat_strict {α : Type} {f : (Fin n → α) → Fin n → ℚ}
    (hf : ∀ (t : Fin n) (x y : Fin n → α), (∀ s < t, x s = y s) → f x t = f y t)
    (t : Fin n) (x y : Fin n → α) (h : ∀ s < t, x s = y s) :
    clipRat (f x) t = clipRat (f y) t :=
  clipRat_congr t fun s hs => hf s x y fun u hu => h u (hu.trans_le hs)

end Networks.Enum
