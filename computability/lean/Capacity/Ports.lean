import Capacity.Edges
import Capacity.Measurement
import Mathlib.Data.Fintype.Sigma

/-! The reduction from game tests to bounded-incidence point copies. The
soundness and spectral gap of the game are hypotheses of this reduction. -/

open Matrix BigOperators
open scoped Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Capacity.Ports

/-- Each ordered test uses two distinct points, and no point is used twice. -/
structure Game {X : Type*} (U : X → Type*) (A T : Type*) where
  port : T × Bool → (Σ x, U x)
  port_injective : Function.Injective port
  losing : T → Finset (A × A)

variable {X A T K G : Type*} {U : X → Type*}
variable [Fintype X] [∀ x, Fintype (U x)] [Fintype A] [Fintype T]
variable [Fintype K] [DecidableEq K] [Fintype G]

local notation "Point" => (Σ x, U x)
local notation "Mat" => Matrix K K ℝ

/-- Sum of losing traces before division by the dimension or number of tests. -/
def testTotal (game : Game U A T) (W : Point → A → Mat) : ℝ :=
  ∑ t, ∑ ab ∈ game.losing t,
    (W (game.port (t, false)) ab.1 * W (game.port (t, true)) ab.2).trace

/-- The sum of squared completeness defects for all points. -/
def defect (Q : Point → A → Mat) : ℝ :=
  ∑ p, ‖(∑ a, Q p a) - 1‖ ^ 2

/-- The sum of squared differences across the consistency edges. -/
def consistency (step : G → ∀ x, U x → U x) (Q : Point → A → Mat) : ℝ :=
  ∑ g, ∑ p : Point, ∑ a, ‖Q p a - Q ⟨p.1, step g p.1 p.2⟩ a‖ ^ 2

/-- Loss before dividing all its terms by the matrix dimension. -/
def rawLoss (game : Game U A T) (step : G → ∀ x, U x → U x)
    (Q : Point → A → Mat) : ℝ :=
  defect Q + 2 * testTotal game Q + consistency step Q

/-- The game loss with normalized traces and squared Frobenius norms. -/
def loss (game : Game U A T) (step : G → ∀ x, U x → U x)
    (Q : Point → A → Mat) : ℝ :=
  rawLoss game step Q / Fintype.card K

/-- The arithmetic mean of a matrix-valued function on a finite type. -/
def mean {V : Type*} [Fintype V] (f : V → Mat) : Mat :=
  (Fintype.card V : ℝ)⁻¹ • ∑ u, f u

private def average (Q : Point → A → Mat) (x : X) (a : A) : Mat :=
  mean fun u : U x => Q ⟨x, u⟩ a

/-- The fibre spectral gap in the form used by the port reduction. -/
def SpectralGap (K : Type*) [Fintype K] (step : G → ∀ x, U x → U x) (κ : ℝ) : Prop :=
  ∀ (x : X) (f : U x → Matrix K K ℝ),
    κ * (∑ u, ‖f u - mean f‖ ^ 2) ≤ ∑ g, ∑ u, ‖f u - f (step g x u)‖ ^ 2

omit [DecidableEq K] in
private theorem projection_posSemidef (P : Mat) (hP : Capacity.Edge.IsProjection P) :
    P.PosSemidef := by
  have hH : Pᴴ = P := by simpa using hP.1
  simpa only [hH, hP.2] using Matrix.posSemidef_conjTranspose_mul_self P

private theorem projection_complement_posSemidef (P : Mat) (hP : Capacity.Edge.IsProjection P) :
    (1 - P).PosSemidef := by
  have hH : (1 - P)ᴴ = 1 - P := by simpa using congrArg (fun M : Mat => 1 - M) hP.1
  have hsq : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP.2, sub_add_cancel]
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Mat) - P)
  rw [hH, hsq] at h
  exact h

private theorem trace_product_nonneg (A B : Mat) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨R, hR, hRR, _⟩ :=
    Capacity.Measurement.exists_povm_normalization (fun _ : Unit => B) (fun _ => hB)
  have heq : R * R = B := by simpa using hRR
  rw [← heq, trace_mul_cycle']
  have h := (hA.conjTranspose_mul_mul_same R).trace_nonneg
  simpa only [hR.isHermitian.eq, mul_assoc] using h

private theorem norm_sq_eq_trace (M : Mat) : ‖M‖ ^ 2 = (Mᴴ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

private theorem contraction_norm (C : Mat) (hC : C.PosSemidef)
    (hc : (1 - C).PosSemidef) : ‖C‖ ≤ Real.sqrt (Fintype.card K) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sq_eq_trace, hC.isHermitian.eq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h₁ := trace_product_nonneg C (1 - C) hC hc
  rw [mul_sub, mul_one, trace_sub] at h₁
  have h₂ := hc.trace_nonneg
  rw [trace_sub, trace_one] at h₂
  linarith

omit [Fintype X] [Fintype A] [Fintype K] [DecidableEq K] in
private theorem average_posSemidef (Q : Point → A → Mat)
    (hQ : ∀ p a, (Q p a).PosSemidef) (x : X) (a : A) : (average Q x a).PosSemidef := by
  unfold average mean
  exact (Matrix.posSemidef_sum _ fun u _ => hQ ⟨x, u⟩ a).smul (by positivity)

omit [Fintype X] [Fintype A] [Fintype K] in
private theorem average_complement_posSemidef [∀ x, Nonempty (U x)] (Q : Point → A → Mat)
    (hQ : ∀ p a, (1 - Q p a).PosSemidef) (x : X) (a : A) :
    (1 - average Q x a).PosSemidef := by
  have hcard : (Fintype.card (U x) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := (Matrix.posSemidef_sum Finset.univ fun u _ => hQ ⟨x, u⟩ a).smul
    (a := (Fintype.card (U x) : ℝ)⁻¹) (by positivity)
  have hscale : (Fintype.card (U x) : ℝ)⁻¹ • (∑ _ : U x, (1 : Mat)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  simpa only [average, mean, Finset.sum_sub_distrib, smul_sub, hscale] using h

private theorem mean_sq_le {V : Type*} [Fintype V] [Nonempty V] (f : V → Mat) :
    (Fintype.card V : ℝ) * ‖mean f‖ ^ 2 ≤ ∑ u, ‖f u‖ ^ 2 := by
  let c := (Fintype.card V : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : ‖mean f‖ ≤ (∑ u, ‖f u‖) / c := by
    rw [mean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
  have hcs : (∑ u, ‖f u‖) ^ 2 ≤ c * ∑ u, ‖f u‖ ^ 2 := by
    simpa [c, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : V => (1 : ℝ)) (fun u => ‖f u‖)
  calc
    c * ‖mean f‖ ^ 2 ≤ c * ((∑ u, ‖f u‖) / c) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm _) hc.le
    _ = (∑ u, ‖f u‖) ^ 2 / c := by field_simp
    _ ≤ _ := (div_le_iff₀ hc).2 (by simpa only [mul_comm] using hcs)

omit [Fintype X] [Fintype K] in
private theorem average_defect [∀ x, Nonempty (U x)] (Q : Point → A → Mat) (x : X) :
    (∑ a, average Q x a) - 1 = mean (fun u : U x => (∑ a, Q ⟨x, u⟩ a) - 1) := by
  have hcard : (Fintype.card (U x) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hscale : (Fintype.card (U x) : ℝ)⁻¹ • (∑ _ : U x, (1 : Mat)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  simp only [mean, average, Finset.sum_sub_distrib, smul_sub, hscale,
    ← Finset.smul_sum]
  rw [Finset.sum_comm]

/-- Pull a perfect projection strategy back to all copies of its questions. -/
theorem loss_zero_of_perfect (game : Game U A T) (step : G → ∀ x, U x → U x)
    (E : X → A → Mat) (hproj : ∀ x a, Capacity.Edge.IsProjection (E x a))
    (hcomplete : ∀ x, (∑ a, E x a) = 1)
    (hperfect : testTotal game (fun p a => E p.1 a) = 0) :
    ∃ Q : Point → A → Mat, (∀ p a, Capacity.Edge.IsProjection (Q p a)) ∧
      loss game step Q = 0 := by
  refine ⟨fun p a => E p.1 a, fun p a => hproj p.1 a, ?_⟩
  simp [loss, rawLoss, defect, consistency, hcomplete, hperfect]

private theorem gap_sum (step : G → ∀ x, U x → U x) (Q : Point → A → Mat)
    (κ : ℝ) (hgap : SpectralGap K step κ) :
    κ * (∑ p : Point, ∑ a, ‖Q p a - average Q p.1 a‖ ^ 2) ≤ consistency step Q := by
  let d := fun (x : X) (u : U x) (a : A) => ‖Q ⟨x, u⟩ a - average Q x a‖ ^ 2
  let b := fun (g : G) (x : X) (u : U x) (a : A) =>
    ‖Q ⟨x, u⟩ a - Q ⟨x, step g x u⟩ a‖ ^ 2
  calc
    _ = ∑ x, ∑ a, κ * (∑ u, d x u a) := by
      simp only [Fintype.sum_sigma, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ ≤ ∑ x, ∑ a, ∑ g, ∑ u, b g x u a := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      exact hgap x (fun u => Q ⟨x, u⟩ a)
    _ = ∑ x, ∑ g, ∑ u, ∑ a, b g x u a := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      exact Finset.sum_comm
    _ = consistency step Q := by
      simp only [consistency, Fintype.sum_sigma]
      exact Finset.sum_comm

/-- The factor controlling the total squared distance of the copies to a
single measurement on their questions. -/
def roundingFactor (A κ : ℝ) : ℝ := 2 / κ + 2 * A * (1 + Real.sqrt A) ^ 2

private theorem rawLoss_control (game : Game U A T) (step : G → ∀ x, U x → U x)
    (Q : Point → A → Mat) (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a)) :
    defect Q ≤ rawLoss game step Q ∧
      2 * testTotal game Q ≤ rawLoss game step Q ∧
      consistency step Q ≤ rawLoss game step Q := by
  have hd : 0 ≤ defect Q := by unfold defect; positivity
  have hc : 0 ≤ consistency step Q := by unfold consistency; positivity
  have ht : 0 ≤ testTotal game Q := by
    unfold testTotal
    apply Finset.sum_nonneg
    intro t _
    apply Finset.sum_nonneg
    intro ab _
    exact trace_product_nonneg _ _ (projection_posSemidef _ (hQ _ _))
      (projection_posSemidef _ (hQ _ _))
  unfold rawLoss
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem exists_measurement_error [∀ x, Nonempty (U x)] [Nonempty A]
    (game : Game U A T) (step : G → ∀ x, U x → U x) (Q : Point → A → Mat)
    (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a))
    (κ : ℝ) (hκ : 0 < κ) (hgap : SpectralGap K step κ) :
    ∃ E : X → A → Mat, (∀ x a, (E x a).PosSemidef) ∧ (∀ x, (∑ a, E x a) = 1) ∧
      (∑ p : Point, ∑ a, ‖Q p a - E p.1 a‖ ^ 2) ≤
        roundingFactor (Fintype.card A) κ * rawLoss game step Q := by
  let D := average Q
  let s := (Fintype.card A : ℝ)
  let c := 1 + Real.sqrt s
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hx (x : X) :=
    Capacity.Measurement.exists_povm_normalization_frobenius (D x)
      (average_posSemidef Q (fun p a => projection_posSemidef _ (hQ p a)) x)
      (average_complement_posSemidef Q (fun p a => projection_complement_posSemidef _ (hQ p a)) x)
  choose E hE hsum herr using hx
  have hmean (x : X) :
      (Fintype.card (U x) : ℝ) * ‖(∑ a, D x a) - 1‖ ^ 2 ≤
        ∑ u : U x, ‖(∑ a, Q ⟨x, u⟩ a) - 1‖ ^ 2 := by
    rw [show (∑ a, D x a) - 1 = _ from average_defect Q x]
    exact mean_sq_le _
  have hmeanE : (∑ p : Point, ∑ a, ‖D p.1 a - E p.1 a‖ ^ 2) ≤ s * c ^ 2 * defect Q := by
    calc
      _ ≤ ∑ p : Point, ∑ _ : A, (c * ‖(∑ a, D p.1 a) - 1‖) ^ 2 := by
        exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (norm_nonneg _) (herr p.1 a) _
      _ = ∑ x, s * c ^ 2 * ((Fintype.card (U x) : ℝ) * ‖(∑ a, D x a) - 1‖ ^ 2) := by
        simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        apply Finset.sum_congr rfl
        intro x _
        dsimp [s]
        ring
      _ ≤ _ := by
        rw [defect, Fintype.sum_sigma, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hmean x) (mul_nonneg hs (sq_nonneg _))
  have hgap' := gap_sum step Q κ hgap
  have hgap'' :
      (∑ p : Point, ∑ a, ‖Q p a - D p.1 a‖ ^ 2) ≤ consistency step Q / κ :=
    (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hgap')
  have herror (p : Point) (a : A) : ‖Q p a - E p.1 a‖ ^ 2 ≤
      2 * (‖Q p a - D p.1 a‖ ^ 2 + ‖D p.1 a - E p.1 a‖ ^ 2) := by
    have hh : Q p a - E p.1 a = (Q p a - D p.1 a) + (D p.1 a - E p.1 a) := by abel
    have h := pow_le_pow_left₀ (norm_nonneg (Q p a - E p.1 a))
      (hh ▸ norm_add_le (Q p a - D p.1 a) (D p.1 a - E p.1 a)) 2
    nlinarith [sq_nonneg (‖Q p a - D p.1 a‖ - ‖D p.1 a - E p.1 a‖)]
  have htotal := rawLoss_control game step Q hQ
  refine ⟨E, hE, hsum, ?_⟩
  calc
    _ ≤ 2 * ((∑ p : Point, ∑ a, ‖Q p a - D p.1 a‖ ^ 2) +
        ∑ p : Point, ∑ a, ‖D p.1 a - E p.1 a‖ ^ 2) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ => herror p a
    _ ≤ 2 * (consistency step Q / κ + s * c ^ 2 * defect Q) := by
      gcongr
    _ ≤ 2 * (rawLoss game step Q / κ + s * c ^ 2 * rawLoss game step Q) := by
      gcongr
      · exact htotal.2.2
      · exact htotal.1
    _ = _ := by unfold roundingFactor; dsimp [c, s]; ring

omit [DecidableEq K] in
private theorem young_dimension (e η : ℝ) (he : 0 ≤ e) (hη : 0 < η) :
    e * Real.sqrt (Fintype.card K) ≤ η * Fintype.card K + e ^ 2 / η := by
  let d := (Fintype.card K : ℝ)
  let r := Real.sqrt d
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have heηr : 0 ≤ e * η * r := by positivity
  change e * r ≤ η * d + e ^ 2 / η
  apply (mul_le_mul_iff_right₀ hη).mp
  have hcancel : η * (e ^ 2 / η) = e ^ 2 := by field_simp
  rw [mul_add, hcancel]
  nlinarith [sq_nonneg (e - η * r), congrArg (fun z : ℝ => η ^ 2 * z) hrsq]

private theorem pair_trace_bound (Q₁ Q₂ E₁ E₂ : Mat)
    (hQ₁ : Q₁.PosSemidef) (hQ₁c : (1 - Q₁).PosSemidef)
    (hE₂ : E₂.PosSemidef) (hE₂c : (1 - E₂).PosSemidef) (η : ℝ) (hη : 0 < η) :
    (E₁ * E₂).trace ≤ (Q₁ * Q₂).trace +
      ((‖Q₁ - E₁‖ ^ 2 / η + ‖Q₂ - E₂‖ ^ 2 / η) + 2 * η * Fintype.card K) := by
  have htrace (H C : Mat) (hC : C.PosSemidef) (hc : (1 - C).PosSemidef) :
      (H * C).trace ≤ η * Fintype.card K + ‖H‖ ^ 2 / η := by
    calc
      _ ≤ |(H * C).trace| := le_abs_self _
      _ ≤ ‖H‖ * ‖C‖ := Capacity.Measurement.abs_trace_mul_le_frobenius H C
      _ ≤ ‖H‖ * Real.sqrt (Fintype.card K) :=
        mul_le_mul_of_nonneg_left (contraction_norm C hC hc) (norm_nonneg _)
      _ ≤ _ := young_dimension ‖H‖ η (norm_nonneg _) hη
  have h₁ := htrace (E₁ - Q₁) E₂ hE₂ hE₂c
  have h₂ := htrace (E₂ - Q₂) Q₁ hQ₁ hQ₁c
  have hsplit : (E₁ * E₂).trace - (Q₁ * Q₂).trace =
      ((E₁ - Q₁) * E₂).trace + ((E₂ - Q₂) * Q₁).trace := by
    rw [trace_mul_comm (E₂ - Q₂) Q₁]
    simp only [sub_mul, mul_sub, trace_sub]
    ring
  rw [norm_sub_rev E₁ Q₁] at h₁
  rw [norm_sub_rev E₂ Q₂] at h₂
  linarith

omit [Fintype A] in
private theorem sum_ports_le (game : Game U A T) (f : Point → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    (∑ t, (f (game.port (t, false)) + f (game.port (t, true)))) ≤ ∑ p, f p := by
  classical
  calc
    _ = ∑ z : T × Bool, f (game.port z) := by simp [Fintype.sum_prod_type, add_comm]
    _ = ∑ p ∈ Finset.univ.image game.port, f p :=
      (Finset.sum_image (fun _ _ _ _ h => game.port_injective h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hf p

private theorem summed_port_charge (game : Game U A T)
    (f : Point → A → ℝ) (hf : ∀ p a, 0 ≤ f p a) (b : ℝ) (hb : 0 ≤ b) :
    (∑ t, ∑ ab ∈ game.losing t,
      ((f (game.port (t, false)) ab.1 + f (game.port (t, true)) ab.2) + b)) ≤
      (Fintype.card A : ℝ) * (∑ p : Point, ∑ a, f p a) +
        Fintype.card T * ((Fintype.card A : ℝ) ^ 2 * b) := by
  let s := (Fintype.card A : ℝ)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  let f₀ := fun t => ∑ a, f (game.port (t, false)) a
  let f₁ := fun t => ∑ a, f (game.port (t, true)) a
  calc
    _ ≤ ∑ t, ∑ ab : A × A, ((f (game.port (t, false)) ab.1 +
        f (game.port (t, true)) ab.2) + b) := by
      apply Finset.sum_le_sum
      intro t _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ab _ _ =>
        add_nonneg (add_nonneg (hf _ _) (hf _ _)) hb
    _ = ∑ t, (s * (f₀ t + f₁ t) + s ^ 2 * b) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, f₀, f₁, s,
        Fintype.card_prod, Nat.cast_mul]
      ring
    _ = s * (∑ t, (f₀ t + f₁ t)) + Fintype.card T * (s ^ 2 * b) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    _ ≤ _ := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_ports_le game (fun p => ∑ a, f p a)
        (fun p => Finset.sum_nonneg fun a _ => hf p a)) hs) le_rfl

private theorem rounded_testTotal (game : Game U A T) (Q : Point → A → Mat)
    (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a))
    (E : X → A → Mat) (hE : ∀ x a, (E x a).PosSemidef)
    (hcomplete : ∀ x, (∑ a, E x a) = 1) (η : ℝ) (hη : 0 < η) :
    testTotal game (fun p a => E p.1 a) ≤ testTotal game Q +
      ((Fintype.card A : ℝ) / η * (∑ p : Point, ∑ a, ‖Q p a - E p.1 a‖ ^ 2) +
        Fintype.card T * ((Fintype.card A : ℝ) ^ 2 * (2 * η * Fintype.card K))) := by
  let f := fun (p : Point) (a : A) => ‖Q p a - E p.1 a‖ ^ 2 / η
  let b := 2 * η * (Fintype.card K : ℝ)
  have hc := summed_port_charge game f (fun p a => by dsimp [f]; positivity) b
    (by dsimp [b]; positivity)
  have herr :
      (∑ t, ∑ ab ∈ game.losing t,
        (E (game.port (t, false)).1 ab.1 * E (game.port (t, true)).1 ab.2).trace) ≤
      testTotal game Q + (∑ t, ∑ ab ∈ game.losing t,
        ((f (game.port (t, false)) ab.1 + f (game.port (t, true)) ab.2) + b)) := by
    simp only [testTotal, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro ab _
    exact pair_trace_bound _ _ _ _ (projection_posSemidef _ (hQ _ _))
      (projection_complement_posSemidef _ (hQ _ _)) (hE _ _)
      (Capacity.Measurement.povm_complement_posSemidef _ (hE _) (hcomplete _) _) η hη
  refine herr.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (Fintype.card A : ℝ) * (∑ p : Point, ∑ a, f p a) +
        Fintype.card T * ((Fintype.card A : ℝ) ^ 2 * b) := hc
    _ = _ := by simp only [f, b, ← Finset.sum_div]; ring

/-- All POVMs in this dimension lose with probability at least `λ`. -/
def Soundness (game : Game U A T) (K : Type*) [Fintype K] [DecidableEq K] (value : ℝ) : Prop :=
  ∀ E : X → A → Matrix K K ℝ, (∀ x a, (E x a).PosSemidef) →
    (∀ x, (∑ a, E x a) = 1) →
    value ≤ testTotal game (fun p a => E p.1 a) / (Fintype.card K * (Fintype.card T : ℝ))

/-- A positive game-loss threshold determined by the answer count, the
spectral gap, the game value bound, and the point budget per test. -/
def gapConstant (A κ value budget : ℝ) : ℝ :=
  let η := value / (4 * A ^ 2)
  value / (2 * (1 / 2 + A / η * roundingFactor A κ) * budget)

theorem gapConstant_pos {A κ value budget : ℝ}
    (hA : 0 < A) (hκ : 0 < κ) (hv : 0 < value) (hb : 0 < budget) :
    0 < gapConstant A κ value budget := by
  unfold gapConstant roundingFactor
  dsimp
  positivity

/-- The nonzero side of the game-loss gap. The constant is independent of
the matrix dimension and of the number of tests. For the projective-plane
ports in the paper, the point budget for point-answer pairs is `42 A`. -/
theorem loss_ge_of_soundness [∀ x, Nonempty (U x)] [Nonempty A] [Nonempty T] [Nonempty K]
    (game : Game U A T) (step : G → ∀ x, U x → U x) (Q : Point → A → Mat)
    (hQ : ∀ p a, Capacity.Edge.IsProjection (Q p a))
    (κ value budget : ℝ) (hκ : 0 < κ) (hv : 0 < value) (hb : 0 < budget)
    (hgap : SpectralGap K step κ) (hsound : Soundness game K value)
    (hbudget : (Fintype.card Point : ℝ) * Fintype.card A ≤ budget * Fintype.card T) :
    gapConstant (Fintype.card A) κ value budget *
        ((Fintype.card Point : ℝ) * Fintype.card A) ≤ loss game step Q := by
  let s := (Fintype.card A : ℝ)
  let k := (Fintype.card K : ℝ)
  let N := (Fintype.card T : ℝ)
  let η := value / (4 * s ^ 2)
  let C := (1 : ℝ) / 2 + s / η * roundingFactor s κ
  have hs : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
  have hk : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hη : 0 < η := by dsimp [η]; positivity
  have hC : 0 < C := by dsimp [C, roundingFactor]; positivity
  have hfee : s ^ 2 * (2 * η * k) = value / 2 * k := by
    dsimp [η]
    field_simp [hs.ne']
    ring
  obtain ⟨E, hE, hcomplete, herr⟩ :=
    exists_measurement_error game step Q hQ κ hκ hgap
  have hr := rounded_testTotal game Q hQ E hE hcomplete η hη
  have hrawTrace : testTotal game Q ≤ rawLoss game step Q / 2 := by
    linarith only [(rawLoss_control game step Q hQ).2.1]
  have htotal :
      testTotal game (fun p a => E p.1 a) ≤ C * rawLoss game step Q + value / 2 * (k * N) := by
    calc
      _ ≤ testTotal game Q +
          (s / η * (∑ p : Point, ∑ a, ‖Q p a - E p.1 a‖ ^ 2) +
            N * (s ^ 2 * (2 * η * k))) := hr
      _ ≤ rawLoss game step Q / 2 +
          (s / η * (roundingFactor s κ * rawLoss game step Q) +
            N * (s ^ 2 * (2 * η * k))) :=
        add_le_add hrawTrace (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) le_rfl)
      _ = _ := by rw [hfee]; dsimp [C]; ring
  have hsound' : value * (k * N) ≤ testTotal game (fun p a => E p.1 a) :=
    (le_div_iff₀ (mul_pos hk hN)).mp (hsound E hE hcomplete)
  have hloss : value / 2 * N ≤ C * loss game step Q := by
    apply (mul_le_mul_iff_right₀ hk).mp
    change k * (value / 2 * N) ≤ k * (C * (rawLoss game step Q / k))
    have hcancel : k * (C * (rawLoss game step Q / k)) = C * rawLoss game step Q := by
      field_simp
    rw [hcancel]
    nlinarith only [hsound', htotal]
  calc
    _ ≤ gapConstant s κ value budget * (budget * N) :=
      mul_le_mul_of_nonneg_left hbudget (gapConstant_pos hs hκ hv hb).le
    _ = (value / 2 * N) / C := by
      change value / (2 * C * budget) * (budget * N) = _
      field_simp [hC.ne', hb.ne']
    _ ≤ _ := (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hloss)

end Capacity.Ports
