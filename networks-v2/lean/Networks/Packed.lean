import Networks.Window
import Capacity.GameFamily
import Mathlib.LinearAlgebra.Matrix.ZPow

/-! The loss bound for one packed game stage, using the printed answer monomials. -/

noncomputable section

namespace Networks.Packed

open Matrix Capacity
open scoped Matrix Matrix.Norms.Frobenius
open Nat.Partrec (Code)

variable {N : ℕ}

/-- The monomial in slot i, using only the printed letters. -/
def effect (B D J : Matrix (Fin N) (Fin N) ℝ) (i : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  B * (Jᴴ) ^ i * D * J ^ i * B

private theorem effect_eq_congruence {B D J : Matrix (Fin N) (Fin N) ℝ}
    (hB : Edge.IsProjection B) (i : ℕ) :
    effect B D J i = (J ^ i * B)ᴴ * D * (J ^ i * B) := by
  have hBstar : Bᴴ = B := by simpa using hB.1
  simp only [effect, conjTranspose_mul, conjTranspose_pow, hBstar, Matrix.mul_assoc]

/-- For an orthogonal shift, the adjoint powers are inverse powers. -/
theorem effect_eq_inv_pow {B D J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : Jᴴ * J = 1) (i : ℕ) :
    effect B D J i = B * (J⁻¹) ^ i * D * J ^ i * B := by
  rw [effect, Matrix.inv_eq_left_inv hJ]

/-- Integer negative powers also give the packed effect for an orthogonal shift. -/
theorem effect_eq_zpow {B D J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : Jᴴ * J = 1) (i : ℕ) :
    effect B D J i = B * J ^ (-i : ℤ) * D * J ^ i * B := by
  rw [effect_eq_inv_pow hJ, Matrix.zpow_neg_natCast, Matrix.inv_pow']

private theorem pow_complement {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : (1 - Jᴴ * J).PosSemidef) (i : ℕ) :
    (1 - (J ^ i)ᴴ * J ^ i).PosSemidef := by
  induction i with
  | zero =>
    simpa using (Matrix.PosSemidef.zero :
      (0 : Matrix (Fin N) (Fin N) ℝ).PosSemidef)
  | succ i ih =>
    rw [pow_succ', conjTranspose_mul]
    convert ih.add (hJ.conjTranspose_mul_mul_same (J ^ i)) using 1
    noncomm_ring

/-- All packed effects lie between zero and the claim projection. The stored
matrix is a positive contraction, and the shift is a contraction. -/
theorem effect_posSemidef {B D J : Matrix (Fin N) (Fin N) ℝ}
    (hB : Edge.IsProjection B) (hD : D.PosSemidef)
    (hcD : (1 - D).PosSemidef) (hJ : (1 - Jᴴ * J).PosSemidef)
    (i : ℕ) : (effect B D J i).PosSemidef ∧ (B - effect B D J i).PosSemidef := by
  rw [effect_eq_congruence hB]
  refine ⟨hD.conjTranspose_mul_mul_same _, ?_⟩
  have hBstar : Bᴴ = B := by simpa using hB.1
  have h := ((pow_complement hJ i).conjTranspose_mul_mul_same B).add
    (hcD.conjTranspose_mul_mul_same (J ^ i * B))
  convert h using 1
  rw [conjTranspose_mul, hBstar]
  calc
    B - B * (J ^ i)ᴴ * D * (J ^ i * B) =
        B * B - B * (J ^ i)ᴴ * D * (J ^ i * B) := by rw [hB.2]
    _ = _ := by noncomm_ring

private theorem projection_bounds {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : Edge.IsProjection D) : D.PosSemidef ∧ (1 - D).PosSemidef := by
  have hDstar : Dᴴ = D := by simpa using hD.1
  have hCstar : (1 - D)ᴴ = 1 - D := by
    simp only [conjTranspose_sub, conjTranspose_one, hDstar]
  have hC : (1 - D) * (1 - D) = 1 - D := by
    calc
      _ = 1 - D - D + D * D := by noncomm_ring
      _ = _ := by rw [hD.2, sub_add_cancel]
  have h := posSemidef_conjTranspose_mul_self ((1 : Matrix (Fin N) (Fin N) ℝ) - D)
  rw [hCstar, hC] at h
  exact ⟨by simpa only [hDstar, hD.2] using posSemidef_conjTranspose_mul_self D, h⟩

/-- Consecutive slots are the sixteen answer occurrences of each question. -/
def answer (F : FiniteGame 16) (B D J : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin F.questions) (b : Fin 16) : Matrix (Fin N) (Fin N) ℝ :=
  effect B D J (16 * x.val + b.val)

/-- Soundness bounds the normalized rank of the claim using the errors on
the printed completeness and losing-product rows. It applies to a compressed
stored answer matrix and shift satisfying the indicated contraction bounds. -/
theorem mass_le (F : FiniteGame 16) (hN : 0 < N) {γ a : ℝ} (hγ : 0 < γ)
    (sound : F.Sound γ) (ha : 0 ≤ a)
    {B D J : Matrix (Fin N) (Fin N) ℝ} (hB : Edge.IsProjection B)
    (hD : D.PosSemidef) (hcD : (1 - D).PosSemidef) (hJ : (1 - Jᴴ * J).PosSemidef)
    (hsum : ∀ x, ‖(∑ b, answer F B D J x b) - B‖ / Real.sqrt N ≤ a)
    (hlose : ∀ t, ∀ ab ∈ F.losing t,
      ‖answer F B D J (F.question (t, false)) ab.1 *
        answer F B D J (F.question (t, true)) ab.2‖ / Real.sqrt N ≤ a) :
    B.trace / N ≤ (2816 / γ) ^ 2 * a ^ 2 :=
  Window.projection_mass_le F hN hγ sound ha hB (answer F B D J)
    (fun x b => (effect_posSemidef hB hD hcD hJ (16 * x.val + b.val)).1)
    (fun x b => (effect_posSemidef hB hD hcD hJ (16 * x.val + b.val)).2)
    hsum hlose

/-- At a nonhalting stage, an orthogonal shift and a stored projection obey the
quadratic rank bound under explicit errors on the actual packed rows. -/
theorem nonhalting_mass_le {γ a : ℝ} (G : FiniteGames 16 γ) (c : Code)
    (hno : ¬ (c.eval 0).Dom) (hN : 0 < N) (hγ : 0 < γ) (ha : 0 ≤ a)
    {B D J : Matrix (Fin N) (Fin N) ℝ} (hB : Edge.IsProjection B)
    (hD : Edge.IsProjection D) (hJ : Jᴴ * J = 1)
    (hsum : ∀ x, ‖(∑ b, answer (G.game c) B D J x b) - B‖ / Real.sqrt N ≤ a)
    (hlose : ∀ t, ∀ ab ∈ (G.game c).losing t,
      ‖answer (G.game c) B D J ((G.game c).question (t, false)) ab.1 *
        answer (G.game c) B D J ((G.game c).question (t, true)) ab.2‖ / Real.sqrt N ≤ a) :
    B.trace / N ≤ (2816 / γ) ^ 2 * a ^ 2 :=
  mass_le (G.game c) hN hγ (G.no c hno) ha hB
    (projection_bounds hD).1 (projection_bounds hD).2
    (by rw [hJ, sub_self]; exact Matrix.PosSemidef.zero) hsum hlose

end Networks.Packed

#print axioms Networks.Packed.effect_eq_inv_pow
#print axioms Networks.Packed.effect_eq_zpow
#print axioms Networks.Packed.effect_posSemidef
#print axioms Networks.Packed.mass_le
#print axioms Networks.Packed.nonhalting_mass_le
