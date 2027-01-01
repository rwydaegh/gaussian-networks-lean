import Letters.Flatten
import Letters.Fano

/-!
Expose the concatenation of channel blocks to the relay schedules.
Time is ordered by block first and then by coordinate within that block.
-/

noncomputable section

namespace Networks

open Letters.Channel MeasureTheory ProbabilityTheory

variable {b n : ℕ}

/-- Extract one chronological block as a linear map. -/
def splitBlock (t : Fin b) : Space (b * n) →ₗ[ℝ] Space n where
  toFun x := (Letters.Operational.flatten b n).symm x t
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

/-- Concatenate chronological channel blocks. -/
abbrev packBlock (x : Fin b → Space n) : Space (b * n) :=
  Letters.Operational.flatten b n x

@[simp] theorem splitBlock_packBlock (t : Fin b) (x : Fin b → Space n) :
    splitBlock t (packBlock x) = x t :=
  congrFun ((Letters.Operational.flatten b n).symm_apply_apply x) t

@[simp] theorem packBlock_splitBlock (x : Space (b * n)) :
    packBlock (fun t => splitBlock t x) = x :=
  (Letters.Operational.flatten b n).apply_symm_apply x

@[simp] theorem splitBlock_apply (t : Fin b) (v : Space (b * n)) (i : Fin n) :
    splitBlock t v i = v (finProdFinEquiv (t, i)) := rfl

theorem packBlock_apply (x : Fin b → Space n) (t : Fin b) (i : Fin n) :
    packBlock x (finProdFinEquiv (t, i)) = x t i :=
  congrArg (fun w : Space n => w i) (splitBlock_packBlock t x)

theorem measurable_splitBlock (t : Fin b) : Measurable (splitBlock (n := n) t) :=
  (splitBlock t).continuous_of_finiteDimensional.measurable

theorem measurable_packBlock : Measurable (@packBlock b n) :=
  Letters.Operational.measurable_flatten b n

theorem packBlock_energy (x : Fin b → Space n) (hx : ∀ t, ‖x t‖ ^ 2 ≤ (n : ℝ)) :
    ‖packBlock x‖ ^ 2 ≤ ((b * n : ℕ) : ℝ) := by
  rw [Letters.Operational.norm_flatten_sq]
  simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) fun t _ => hx t)

theorem block_index_lt {s t : Fin b} (h : s < t) (i j : Fin n) :
    finProdFinEquiv (s, i) < finProdFinEquiv (t, j) := by
  change i.val + n * s.val < j.val + n * t.val
  calc
    i.val + n * s.val < n * (s.val + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ n * t.val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
    _ ≤ j.val + n * t.val := Nat.le_add_left _ _

/-- A map whose output block uses only earlier input blocks is strictly
causal at every individual channel use. -/
theorem packBlock_strict (R : (Fin b → Space n) → Fin b → Space n)
    (h : ∀ t x y, (∀ s < t, x s = y s) → R x t = R y t)
    (u : Fin (b * n)) (v w : Space (b * n)) (he : ∀ s < u, v s = w s) :
    packBlock (R (fun s => splitBlock s v)) u = packBlock (R (fun s => splitBlock s w)) u := by
  obtain ⟨⟨t, i⟩, rfl⟩ := finProdFinEquiv.surjective u
  rw [packBlock_apply, packBlock_apply]
  have hprev (s : Fin b) (hs : s < t) : splitBlock s v = splitBlock s w := by
    ext j
    exact he _ (block_index_lt hs j i)
  exact congrArg (fun word : Space n => word i) (h t _ _ hprev)

/-- Independent standard Gaussian block noises concatenate to one standard
Gaussian word at the full length. -/
theorem measurePreserving_packBlock :
    MeasurePreserving (@packBlock b n) (Measure.pi (fun _ : Fin b => stdGaussian (Space n)))
      (stdGaussian (Space (b * n))) :=
  Letters.Operational.measurePreserving_flatten b n

/-- Splitting a white Gaussian word gives independent white Gaussian blocks. -/
theorem measurePreserving_splitBlock :
    MeasurePreserving (fun x : Space (b * n) => fun t => splitBlock t x)
      (stdGaussian (Space (b * n))) (Measure.pi (fun _ : Fin b => stdGaussian (Space n))) :=
  Letters.Operational.measurePreserving_flatten_symm b n

/-- Each component of a uniformly chosen finite block message is uniform. -/
theorem uniform_eval {M : Type} [Fintype M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (a : Fin b) :
    MeasurePreserving (fun w : Fin b → M => w a) (Letters.Fano.uniform (Fin b → M))
      (Letters.Fano.uniform M) := by
  have he : Letters.Fano.uniform (Fin b → M) = Measure.pi (fun _ : Fin b => Letters.Fano.uniform M) := by
    apply Measure.ext_of_singleton
    intro x
    rw [Measure.pi_singleton]
    simp [Letters.Fano.uniform, ENNReal.inv_pow]
  rw [he]
  exact measurePreserving_eval _ a

end Networks
