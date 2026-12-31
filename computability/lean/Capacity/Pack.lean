import Capacity.Operational
import Letters.Flatten

/-! Packing blocks of vector-channel uses in coordinate-major order. -/

noncomputable section

namespace Capacity.Channel

open MeasureTheory ProbabilityTheory Letters.Channel Letters.Operational WithLp

/-- The block number and the within-block time give one time index. -/
def blockTime (k m : ℕ) : Fin m × Fin k ≃ Fin (k * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m k))

variable (H : Capacity.Channel) (k m : ℕ)

/-- Reorder indices from blocks of coordinate-major words into one such word. -/
def packIndex : Fin m × Fin (H.d*k) ≃ Fin (H.d*(k*m)) where
  toFun p :=
    let q := finProdFinEquiv.symm p.2
    finProdFinEquiv (q.1, blockTime k m (p.1, q.2))
  invFun z :=
    let q := finProdFinEquiv.symm z
    let p := (blockTime k m).symm q.2
    (p.1, finProdFinEquiv (q.1, p.2))
  left_inv := by
    rintro ⟨b, j⟩
    obtain ⟨⟨a, t⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp
  right_inv := by
    intro z
    obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨⟨b, t⟩, rfl⟩ := (blockTime k m).surjective j
    simp

@[simp] theorem packIndex_apply (b : Fin m) (a : Fin H.d) (t : Fin k) :
    H.packIndex k m (b, finProdFinEquiv (a, t)) =
      finProdFinEquiv (a, blockTime k m (b, t)) := by
  change finProdFinEquiv
    ((finProdFinEquiv.symm (finProdFinEquiv (a, t))).1,
      blockTime k m (b, (finProdFinEquiv.symm (finProdFinEquiv (a, t))).2)) = _
  rw [Equiv.symm_apply_apply]

/-- Concatenate vector-channel blocks, using time order within each coordinate. -/
def pack : (Fin m → Space (H.d*k)) ≃ₗ[ℝ] Space (H.d*(k*m)) where
  toFun X := toLp 2 fun j => X ((H.packIndex k m).symm j).1 ((H.packIndex k m).symm j).2
  invFun Y b := toLp 2 fun j => Y (H.packIndex k m (b, j))
  left_inv X := by
    funext b
    ext j
    change X ((H.packIndex k m).symm (H.packIndex k m (b, j))).1
      ((H.packIndex k m).symm (H.packIndex k m (b, j))).2 = X b j
    rw [Equiv.symm_apply_apply]
  right_inv Y := by
    ext j
    exact congrArg (fun l => Y l) ((H.packIndex k m).apply_symm_apply j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pack_apply_index (X : Fin m → Space (H.d*k)) (b : Fin m)
    (j : Fin (H.d*k)) : H.pack k m X (H.packIndex k m (b, j)) = X b j := by
  change X ((H.packIndex k m).symm (H.packIndex k m (b, j))).1
    ((H.packIndex k m).symm (H.packIndex k m (b, j))).2 = X b j
  rw [Equiv.symm_apply_apply]

theorem norm_pack_sq (X : Fin m → Space (H.d*k)) :
    ‖H.pack k m X‖ ^ 2 = ∑ b, ‖X b‖ ^ 2 := by
  simp only [Space, EuclideanSpace.real_norm_sq_eq]
  rw [← (H.packIndex k m).sum_comp (fun j => (H.pack k m X j) ^ 2), Fintype.sum_prod_type]
  simp only [pack_apply_index]

theorem measurable_pack : Measurable (H.pack k m) :=
  (H.pack k m).toLinearMap.continuous_of_finiteDimensional.measurable

theorem measurable_pack_symm : Measurable (H.pack k m).symm :=
  (H.pack k m).symm.toLinearMap.continuous_of_finiteDimensional.measurable

/-- The measurable equivalence for packing and unpacking whole words. -/
def packMeasurableEquiv : (Fin m → Space (H.d*k)) ≃ᵐ Space (H.d*(k*m)) where
  toEquiv := (H.pack k m).toEquiv
  measurable_toFun := H.measurable_pack k m
  measurable_invFun := H.measurable_pack_symm k m

/-- Change from the usual block-major concatenation to the channel's order. -/
private def packReorder : Space (m*(H.d*k)) ≃ₗᵢ[ℝ] Space (H.d*(k*m)) where
  toLinearEquiv := (flatten m (H.d*k)).symm.trans (H.pack k m)
  norm_map' x := by
    change ‖H.pack k m ((flatten m (H.d*k)).symm x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), H.norm_pack_sq, ← norm_flatten_sq]
    simp

theorem measurePreserving_pack :
    MeasurePreserving (H.pack k m)
      (Measure.pi (fun _ : Fin m => stdGaussian (Space (H.d*k))))
      (stdGaussian (Space (H.d*(k*m)))) := by
  have hreorder : MeasurePreserving (H.packReorder k m)
      (stdGaussian (Space (m*(H.d*k)))) (stdGaussian (Space (H.d*(k*m)))) :=
    ⟨(H.packReorder k m).continuous.measurable, stdGaussian_map _⟩
  have h := hreorder.comp (measurePreserving_flatten m (H.d*k))
  have he : (H.packReorder k m) ∘ (flatten m (H.d*k)) = H.pack k m := by
    funext X
    change H.pack k m ((flatten m (H.d*k)).symm (flatten m (H.d*k) X)) = _
    rw [LinearEquiv.symm_apply_apply]
  rwa [he] at h

theorem measurePreserving_pack_symm :
    MeasurePreserving (H.pack k m).symm
      (stdGaussian (Space (H.d*(k*m))))
      (Measure.pi (fun _ : Fin m => stdGaussian (Space (H.d*k)))) :=
  MeasurePreserving.symm (H.packMeasurableEquiv k m) (H.measurePreserving_pack k m)

theorem timeSlice_pack (X : Fin m → Space (H.d*k)) (b : Fin m) (t : Fin k) :
    H.timeSlice (k*m) (H.pack k m X) (blockTime k m (b, t)) = H.timeSlice k (X b) t := by
  ext a
  change H.pack k m X (finProdFinEquiv (a, blockTime k m (b, t))) = _
  rw [← H.packIndex_apply, H.pack_apply_index]
  rfl

/-- Applying the channel blockwise commutes with packing. -/
theorem pack_lift (M : Matrix (Fin H.d) (Fin H.d) ℚ) (X : Fin m → Space (H.d*k)) :
    H.pack k m (fun b => (H.lift k M).toEuclideanLin (X b)) =
      (H.lift (k*m) M).toEuclideanLin (H.pack k m X) := by
  ext q
  obtain ⟨⟨b, j⟩, rfl⟩ := (H.packIndex k m).surjective q
  obtain ⟨⟨a, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [H.packIndex_apply]
  change H.timeSlice (k*m) (H.pack k m (fun b => (H.lift k M).toEuclideanLin (X b)))
      (blockTime k m (b, t)) a =
    H.timeSlice (k*m) ((H.lift (k*m) M).toEuclideanLin (H.pack k m X))
      (blockTime k m (b, t)) a
  simp only [timeSlice_pack, timeSlice_lift]

end Capacity.Channel
