import Networks.HeatFaintRegression
import Networks.HeatFaintJensen

/-! The squared error in the posterior mean obtained from the shared-noise
regression controls relative Fisher information for the weak observation. -/

noncomputable section

namespace Networks.Heat

open Letters.Channel Matrix MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The density of the weak observation of a finite signal at power s. -/
def faintObservationDensity (p : Ω → ℝ) (B : Ω → Space n) (s : ℝ) :
    Space n → ℝ :=
  mixtureDensity p (fun ω => Real.sqrt s • B ω) 1

/-- Average squared norm with respect to the given density. -/
def densityEnergy (f : Space n → ℝ) (g : Space n → Space n) : ℝ :=
  ∫ x, f x * ‖g x‖ ^ 2

/-- Posterior error for B under the weak observation. -/
def faintPosteriorError (p : Ω → ℝ) (B : Ω → Space n)
    (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x : Space n) : Space n :=
  faintPosteriorMean p B B s x - gaussianBPosterior S s x

/-- Difference of the two conditional means of the auxiliary observation
that shares the weak observation's variance-three noise. -/
def faintAuxiliaryError (p : Ω → ℝ) (A B : Ω → Space n)
    (S : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x : Space n) : Space n :=
  (1 - 3 * s) • faintPosteriorError p B S s x + faintPosteriorMean p B A s x

private theorem norm_sq_le_regression {c : ℝ} (hc : 1 / 2 ≤ c) (u v : Space n) :
    ‖u‖ ^ 2 ≤ 8 * (‖c • u + v‖ ^ 2 + ‖v‖ ^ 2) := by
  have hc0 : 0 ≤ c := by linarith
  have ht := norm_sub_le (c • u + v) v
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc0] at ht
  have hhalf : ‖u‖ ≤ 2 * (‖c • u + v‖ + ‖v‖) := by
    have hc' := mul_le_mul_of_nonneg_right hc (norm_nonneg u)
    linarith
  have hsq := (sq_le_sq₀ (norm_nonneg u) (by positivity)).mpr hhalf
  nlinarith only [hsq, sq_nonneg (‖c • u + v‖ - ‖v‖)]

/-- Bound the error on B by the error on the auxiliary observation and the
predictable part of A. -/
theorem faintPosteriorEnergy_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (A B : Ω → Space n)
    (S : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : s ≤ 1 / 6)
    (haux : Integrable (fun x => faintObservationDensity p B s x *
      ‖faintAuxiliaryError p A B S s x‖ ^ 2))
    (hA : Integrable (fun x => faintObservationDensity p B s x *
      ‖faintPosteriorMean p B A s x‖ ^ 2))
    (hmeas : AEStronglyMeasurable (fun x => faintObservationDensity p B s x *
      ‖faintPosteriorError p B S s x‖ ^ 2) volume) :
    densityEnergy (faintObservationDensity p B s) (faintPosteriorError p B S s) ≤
      8 * (densityEnergy (faintObservationDensity p B s) (faintAuxiliaryError p A B S s) +
        densityEnergy (faintObservationDensity p B s) (faintPosteriorMean p B A s)) := by
  let f := faintObservationDensity p B s
  let u := faintPosteriorError p B S s
  let v := faintPosteriorMean p B A s
  let w := faintAuxiliaryError p A B S s
  have hf : ∀ x, 0 ≤ f x := fun x => (mixtureDensity_pos _ Matrix.PosDef.one hp hp1 x).le
  have hc : 1 / 2 ≤ 1 - 3 * s := by linarith
  have hpt (x : Space n) :
      f x * ‖u x‖ ^ 2 ≤ 8 * (f x * ‖w x‖ ^ 2 + f x * ‖v x‖ ^ 2) := by
    have hb := mul_le_mul_of_nonneg_left (norm_sq_le_regression hc (u x) (v x)) (hf x)
    change f x * ‖u x‖ ^ 2 ≤ f x * (8 * (‖w x‖ ^ 2 + ‖v x‖ ^ 2)) at hb
    convert hb using 1 <;> ring
  have hlo : Integrable (fun x => f x * ‖u x‖ ^ 2) := by
    refine ((haux.add hA).const_mul 8).mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf x) (sq_nonneg _))]
    exact hpt x
  have hhi := (haux.add hA).const_mul 8
  have hint := integral_mono hlo hhi hpt
  rw [integral_const_mul] at hint
  simp only [Pi.add_apply] at hint
  rw [integral_add haux hA] at hint
  exact hint

end Networks.Heat
