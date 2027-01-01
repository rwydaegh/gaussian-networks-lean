import Networks.BlockSpace

/-! Each independent use of an inner code occupies the first `n` coordinates
of a chronological block of length `n + 1`. Its last coordinate is silent. -/

noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory ProbabilityTheory

variable {B n : ℕ}

def dropLast : Space (n + 1) →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun i : Fin n => x i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dropLast_apply (x : Space (n + 1)) (i : Fin n) :
    dropLast x i = x i.castSucc := rfl

def part (b : Fin B) : Space (B * (n + 1)) →ₗ[ℝ] Space n :=
  dropLast.comp (splitBlock b)

@[simp] theorem part_apply (b : Fin B) (x : Space (B * (n + 1))) (i : Fin n) :
    part b x i = splitBlock b x i.castSucc := rfl

theorem measurable_part (b : Fin B) : Measurable (part (n := n) b) :=
  (part b).continuous_of_finiteDimensional.measurable

def pad (x : Space n) : Space (n + 1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) 0)

@[simp] theorem pad_castSucc (x : Space n) (i : Fin n) : pad x i.castSucc = x i :=
  by simp [pad]

@[simp] theorem pad_last (x : Space n) : pad x (Fin.last n) = 0 :=
  by simp [pad]

theorem measurable_pad : Measurable (@pad n) := by
  apply (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_const
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact (EuclideanSpace.proj j : Space n →L[ℝ] ℝ).measurable

def join (x : Fin B → Space n) : Space (B * (n + 1)) :=
  packBlock fun b => pad (x b)

theorem measurable_join : Measurable (@join B n) :=
  measurable_packBlock.comp <| measurable_pi_iff.mpr fun b =>
    measurable_pad.comp (measurable_pi_apply b)

@[simp] theorem part_join (b : Fin B) (x : Fin B → Space n) :
    part b (join x) = x b := by
  ext i
  rw [part_apply, join, splitBlock_packBlock, pad_castSucc]

theorem pad_energy (x : Space n) : ‖pad x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_castSucc]
  simp

theorem join_energy (x : Fin B → Space n) :
    ‖join x‖ ^ 2 = ∑ b, ‖x b‖ ^ 2 := by
  simp only [join, packBlock, Letters.Operational.norm_flatten_sq, pad_energy]

theorem parts_energy_le (x : Space (B * (n + 1))) :
    ∑ b : Fin B, ‖part b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have he : ‖x‖ ^ 2 = ∑ b, ‖splitBlock (n := n + 1) b x‖ ^ 2 := by
    simpa only [packBlock_splitBlock] using
      (show ‖packBlock (fun b : Fin B => splitBlock (n := n + 1) b x)‖ ^ 2 =
        ∑ b, ‖splitBlock (n := n + 1) b x‖ ^ 2 from
        Letters.Operational.norm_flatten_sq _)
  rw [he]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [Space, EuclideanSpace.real_norm_sq_eq, part_apply]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (splitBlock b x i) ^ 2)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Resetting a strict relay at every block boundary preserves strict
causality, including on input histories that have probability zero. -/
theorem join_strict (R : Space n → Space n)
    (h : ∀ (t : Fin n) (x y : Space n), (∀ s < t, x s = y s) → R x t = R y t)
    (u : Fin (B * (n + 1))) (v w : Space (B * (n + 1)))
    (he : ∀ s < u, v s = w s) :
    join (fun b => R (part b v)) u = join (fun b => R (part b w)) u := by
  obtain ⟨⟨b,i⟩,rfl⟩ := (finProdFinEquiv (m := B) (n := n + 1)).surjective u
  rw [join, join, packBlock_apply, packBlock_apply]
  cases i using Fin.lastCases with
  | last => rw [pad_last, pad_last]
  | cast t =>
    rw [pad_castSucc, pad_castSucc]
    apply h
    intro s hs
    exact he (finProdFinEquiv (b, s.castSucc)) (Nat.add_lt_add_right hs _)

end Networks.Enum
