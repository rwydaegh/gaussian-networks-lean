import Capacity.Walsh
import Capacity.Twirl
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel

/-! The Frobenius distance bound for the repeated register blocks. -/

namespace Capacity.Register

open Finset Matrix

noncomputable section

private def frobVec {L : Type*} (M : Matrix L L ℝ) : EuclideanSpace ℝ (L × L) :=
  WithLp.toLp 2 fun p => M p.1 p.2

private def frobNorm {L : Type*} [Fintype L] (M : Matrix L L ℝ) : ℝ :=
  ‖frobVec M‖

private theorem frobenius_norm_sq {L : Type*} [Fintype L] (M : Matrix L L ℝ) :
    frobNorm M ^ 2 = frobeniusSq M := by
  rw [frobNorm, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem frobNorm_nonneg {L : Type*} [Fintype L] (M : Matrix L L ℝ) :
    0 ≤ frobNorm M := norm_nonneg _

private theorem frobenius_norm {L : Type*} [Fintype L] (M : Matrix L L ℝ) :
    frobNorm M = Real.sqrt (frobeniusSq M) := by
  rw [← frobenius_norm_sq, Real.sqrt_sq (frobNorm_nonneg M)]

private theorem frobNorm_add_le {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) :
    frobNorm (P + Q) ≤ frobNorm P + frobNorm Q :=
  norm_add_le (frobVec P) (frobVec Q)

private theorem frobNorm_sub_le {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) :
    frobNorm (P - Q) ≤ frobNorm P + frobNorm Q :=
  norm_sub_le (frobVec P) (frobVec Q)

private theorem frobNorm_sub_rev {L : Type*} [Fintype L] (P Q : Matrix L L ℝ) :
    frobNorm (P - Q) = frobNorm (Q - P) :=
  norm_sub_rev (frobVec P) (frobVec Q)

private theorem commutator_sub_norm {L : Type*} [Fintype L] [DecidableEq L]
    (w : L → ℝ) (hw : ∀ l, w l = 1 ∨ w l = -1) (P T : Matrix L L ℝ) :
    frobNorm (Matrix.diagonal w * T - T * Matrix.diagonal w) ≤
      frobNorm (Matrix.diagonal w * P - P * Matrix.diagonal w) + 2 * frobNorm (P - T) := by
  let W := Matrix.diagonal w
  have hleft (M : Matrix L L ℝ) : frobNorm (W * M) = frobNorm M := by
    simp only [frobenius_norm]
    apply congrArg Real.sqrt
    unfold frobeniusSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change ((Matrix.diagonal w * M) i j) ^ 2 = _
    rw [Matrix.diagonal_mul]
    rcases hw i with hi | hi <;> simp [hi]
  have hright (M : Matrix L L ℝ) : frobNorm (M * W) = frobNorm M := by
    simp only [frobenius_norm]
    apply congrArg Real.sqrt
    unfold frobeniusSq
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change ((M * Matrix.diagonal w) i j) ^ 2 = _
    rw [Matrix.mul_diagonal]
    rcases hw j with hj | hj <;> simp [hj]
  change frobNorm (W * T - T * W) ≤ frobNorm (W * P - P * W) + 2 * frobNorm (P - T)
  have hsplit : W * T - T * W = (W * P - P * W) + (W * (T - P) - (T - P) * W) := by
    rw [mul_sub, sub_mul]
    abel
  calc
    frobNorm (W * T - T * W) ≤ frobNorm (W * P - P * W) + frobNorm (W * (T - P) - (T - P) * W) := by
      rw [hsplit]
      exact frobNorm_add_le _ _
    _ ≤ _ := by
      have h := frobNorm_sub_le (W * (T - P)) ((T - P) * W)
      rw [hleft, hright, frobNorm_sub_rev T P, ← two_mul] at h
      exact add_le_add_right h _

private theorem distance_of_gap {I A K : Type*} [Fintype I] [Fintype A] [Fintype K]
    [DecidableEq I] [DecidableEq A] [DecidableEq K]
    (D F : I → I → Matrix K K ℝ) (w : I → A → ℝ)
    (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (hd : ∀ i j, i ≠ j → Fintype.card A ≤ 4 * (rowDisagreements (w i) (w j)).card)
    (hf : ∀ i j, Fintype.card A * Fintype.card A ≤
      4 * (offDisagreements (w i) (w j)).card)
    (P : Matrix (I × A × K) (I × A × K) ℝ) (κ E : ℝ)
    (hκ : 0 < κ)
    (hgap : κ * frobeniusSq (P - invariantMatrix D F) ≤ E)
    (hcomm : frobeniusSq (signMatrix w * P - P * signMatrix w) ≤ E) :
    frobeniusSq (P - registerMatrix D) ≤ (1 + 3 / Real.sqrt κ) ^ 2 * E := by
  let T := invariantMatrix (A := A) D F
  let X := registerMatrix (A := A) D
  let w' : I × A × K → ℝ := fun (i, a, _) => w i a
  let W := Matrix.diagonal w'
  have hw' : ∀ q, w' q = 1 ∨ w' q = -1 := fun (i, a, _) => hw i a
  change frobeniusSq (P - X) ≤ _
  have hgap' : κ * frobNorm (P - T) ^ 2 ≤ E := by rwa [frobenius_norm_sq]
  have hE : 0 ≤ E := (mul_nonneg hκ.le (sq_nonneg _)).trans hgap'
  have hcomm' : frobNorm (W * P - P * W) ≤ Real.sqrt E :=
    Real.le_sqrt_of_sq_le (by rwa [frobenius_norm_sq])
  have hclose : frobNorm (P - T) ≤ Real.sqrt E / Real.sqrt κ := by
    rw [← Real.sqrt_div hE κ]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hκ).mpr (by rwa [mul_comm]))
  have hproj : frobNorm (T - X) ≤ frobNorm (W * T - T * W) := by
    apply (sq_le_sq₀ (frobNorm_nonneg (T - X)) (frobNorm_nonneg (W * T - T * W))).mp
    rw [frobenius_norm_sq, frobenius_norm_sq]
    exact invariant_register_distance D F w hw hd hf
  have hsplit : P - X = (P - T) + (T - X) := by abel
  have hbound : frobNorm (P - X) ≤ (1 + 3 / Real.sqrt κ) * Real.sqrt E := calc
    frobNorm (P - X) ≤ frobNorm (P - T) + frobNorm (T - X) := by
      rw [hsplit]
      exact frobNorm_add_le _ _
    _ ≤ frobNorm (P - T) + (frobNorm (W * P - P * W) + 2 * frobNorm (P - T)) := by
      refine add_le_add_right (hproj.trans ?_) _
      exact commutator_sub_norm w' hw' P T
    _ ≤ Real.sqrt E / Real.sqrt κ + (Real.sqrt E + 2 * (Real.sqrt E / Real.sqrt κ)) :=
      add_le_add hclose (add_le_add hcomm' (mul_le_mul_of_nonneg_left hclose (by norm_num)))
    _ = _ := by ring
  have h := (sq_le_sq₀ (frobNorm_nonneg (P - X)) ((frobNorm_nonneg (P - X)).trans hbound)).mpr hbound
  rwa [frobenius_norm_sq, mul_pow, Real.sq_sqrt hE] at h

section BlockDistance

open Capacity.Twirl

variable {I A K G : Type*} [Fintype I] [Fintype A] [Fintype K]
variable [DecidableEq I] [DecidableEq A] [DecidableEq K] [Group G]

local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

/-- The block-distance energy in the unnormalized Frobenius convention.
Dividing by the matrix dimension gives the energy in the normalized trace convention. -/
def blockEnergy (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (P : Mat) : ℝ :=
  (∑ g ∈ S, frobeniusSq (P - permute ρ g P)) +
    frobeniusSq (signMatrix w * P - P * signMatrix w)

variable [Fintype G]

/-- An orthogonal projection onto the repeated register blocks is a positive
contraction and satisfies the block-distance estimate. -/
theorem block_distance (ρ : G →* Equiv.Perm A) (S : Finset G) (a₀ : A)
    (htrans : ∀ a b : A, ∃ g : G, ρ g a = b)
    (hpair : ∀ a b c d : A, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d)
    (w : I → A → ℝ)
    (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (hd : ∀ i j, i ≠ j → Fintype.card A ≤ 4 * (rowDisagreements (w i) (w j)).card)
    (hf : ∀ i j, Fintype.card A * Fintype.card A ≤
      4 * (offDisagreements (w i) (w j)).card)
    (κ : ℝ) (hκ : 0 < κ)
    (P : Mat) (hs : Pᵀ = P) (hi : P * P = P)
    (hgap : κ * frobeniusSq (P - average ρ P) ≤ ∑ g ∈ S, frobeniusSq (P - permute ρ g P)) :
    ∃ D : I → I → Matrix K K ℝ,
      let X : Mat := registerMatrix D
      X.PosSemidef ∧ (1 - X).PosSemidef ∧
        (∀ B : I → I → Matrix K K ℝ, frobeniusPair (P - X) (registerMatrix B) = 0) ∧
        frobeniusSq (P - X) ≤ (1 + 3 / Real.sqrt κ) ^ 2 * blockEnergy ρ S w P := by
  obtain ⟨D, F, hT⟩ := average_invariantMatrix ρ a₀ htrans hpair P
  obtain ⟨hpos, hcomp⟩ := average_posContraction ρ P hs hi
  rw [hT] at hpos hcomp hgap
  obtain ⟨hX, hXc⟩ := register_posContraction D F hpos hcomp
  refine ⟨D, hX, hXc, fun B => average_register_residual_orthogonal ρ P D F B hT, ?_⟩
  apply distance_of_gap D F w hw hd hf P κ _ hκ
  · exact hgap.trans (le_add_of_nonneg_right (by unfold frobeniusSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by unfold frobeniusSq; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

end BlockDistance

/-- The padded Walsh signs give the block-distance lemma for a finite
doubly transitive action with a spectral gap. -/
theorem exists_walsh_block_distance {G K : Type*} [Group G] [Fintype G]
    [Fintype K] [DecidableEq K] (n r : ℕ) (hn : 8 * n ≤ r) (hr : 8 ≤ r)
    (ρ : G →* Equiv.Perm (Fin r)) (S : Finset G)
    (htrans : ∀ a b : Fin r, ∃ g : G, ρ g a = b)
    (hpair : ∀ a b c d : Fin r, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d)
    (κ : ℝ) (hκ : 0 < κ)
    (hgap : ∀ P : Matrix (Fin n × Fin r × K) (Fin n × Fin r × K) ℝ,
      κ * frobeniusSq (P - Twirl.average ρ P) ≤
        ∑ g ∈ S, frobeniusSq (P - Twirl.permute ρ g P)) :
    ∃ w : Fin n → Fin r → ℝ, (∀ i a, w i a = 1 ∨ w i a = -1) ∧
      ∀ P : Matrix (Fin n × Fin r × K) (Fin n × Fin r × K) ℝ,
        Pᵀ = P → P * P = P →
        ∃ D : Fin n → Fin n → Matrix K K ℝ,
          let X : Matrix (Fin n × Fin r × K) (Fin n × Fin r × K) ℝ := registerMatrix D
          X.PosSemidef ∧ (1 - X).PosSemidef ∧
            (∀ B : Fin n → Fin n → Matrix K K ℝ,
              Twirl.frobeniusPair (P - X) (registerMatrix B) = 0) ∧
            frobeniusSq (P - X) ≤ (1 + 3 / Real.sqrt κ) ^ 2 * blockEnergy ρ S w P := by
  obtain ⟨w, hw, hd, hf⟩ := exists_walsh_signs n r hn hr
  refine ⟨w, hw, fun P hs hi => ?_⟩
  exact block_distance ρ S ⟨0, by omega⟩ htrans hpair w hw
    (by simpa only [Fintype.card_fin] using hd)
    (by simpa only [Fintype.card_fin] using hf) κ hκ P hs hi (hgap P)

end

end Capacity.Register
