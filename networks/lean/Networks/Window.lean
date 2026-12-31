import Capacity.PortAssign

/-!
A finite test inside the claimed part of a game window. The loss is the
uniform average over tests, so the estimate does not grow with the number
of tests. The matrices in the first estimate use the ordinary Frobenius
norm. The final estimate divides all errors by the ambient square root.
-/

noncomputable section

namespace Networks.Window

open Matrix Capacity
open scoped Matrix Matrix.Norms.Frobenius

variable {k : ℕ}

private theorem norm_sq (M : Matrix (Fin k) (Fin k) ℝ) :
    ‖M‖ ^ 2 = (Mᴴ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

private theorem norm_le_root (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : C.PosSemidef) (hc : (1 - C).PosSemidef) : ‖C‖ ≤ Real.sqrt k := by
  obtain ⟨R, hR, hRR, _⟩ :=
    Measurement.exists_povm_normalization (fun _ : Unit => C) (fun _ => hC)
  have heq : R * R = C := by simpa using hRR
  have ht : 0 ≤ ((1 - C) * C).trace := by
    conv_rhs => rhs; rw [← heq]
    rw [trace_mul_cycle']
    simpa only [hR.isHermitian.eq, heq, mul_assoc] using
      (hc.conjTranspose_mul_mul_same R).trace_nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sq, hC.isHermitian.eq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sub_mul, one_mul, trace_sub] at ht
  have hb := hc.trace_nonneg
  rw [trace_sub, trace_one, Fintype.card_fin] at hb
  linarith

private theorem trace_bound (M C : Matrix (Fin k) (Fin k) ℝ)
    (hC : C.PosSemidef) (hc : (1 - C).PosSemidef) {d : ℝ} (hd : ‖M‖ ≤ d) :
    (M * C).trace ≤ d * Real.sqrt k :=
  (le_abs_self _).trans ((Measurement.abs_trace_mul_le_frobenius M C).trans
    (mul_le_mul hd (norm_le_root C hC hc) (norm_nonneg _) ((norm_nonneg _).trans hd)))

private theorem losing_trace (D₁ D₂ E₁ E₂ : Matrix (Fin k) (Fin k) ℝ)
    (hD : D₁.PosSemidef) (hcD : (1 - D₁).PosSemidef)
    (hE : E₂.PosSemidef) (hcE : (1 - E₂).PosSemidef)
    {d : ℝ} (hpair : ‖D₁ * D₂‖ ≤ d) (h₁ : ‖D₁ - E₁‖ ≤ 5 * d)
    (h₂ : ‖D₂ - E₂‖ ≤ 5 * d) : (E₁ * E₂).trace ≤ 11 * d * Real.sqrt k := by
  rw [norm_sub_rev] at h₁ h₂
  have hleft := trace_bound _ _ hE hcE h₁
  have hright := trace_bound _ _ hD hcD h₂
  have hprod := trace_bound _ 1 Matrix.PosSemidef.one
    (by rw [sub_self]; exact Matrix.PosSemidef.zero) hpair
  rw [mul_one] at hprod
  rw [trace_mul_comm (E₂ - D₂) D₁] at hright
  rw [sub_mul, trace_sub] at hleft
  rw [mul_sub, trace_sub] at hright
  linarith

variable (F : FiniteGame 16)

/-- Every losing pair in a normalized measurement contributes at most
eleven times the common error times the square root of the corner size. -/
theorem exists_measurement {d : ℝ}
    (D : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (hD : ∀ x a, (D x a).PosSemidef)
    (hcD : ∀ x a, (1 - D x a).PosSemidef)
    (hsum : ∀ x, ‖(∑ a, D x a) - 1‖ ≤ d)
    (hlose : ∀ t, ∀ ab ∈ F.losing t,
      ‖D (F.question (t, false)) ab.1 * D (F.question (t, true)) ab.2‖ ≤ d) :
    ∃ E : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ,
      (∀ x a, (E x a).PosSemidef) ∧ (∀ x, (∑ a, E x a) = 1) ∧
      ∀ t, ∀ ab ∈ F.losing t,
        (E (F.question (t, false)) ab.1 * E (F.question (t, true)) ab.2).trace ≤
          11 * d * Real.sqrt k := by
  choose E hE hs herr using fun x =>
    Measurement.exists_povm_normalization_frobenius (D x) (hD x) (hcD x)
  have he (x : Fin F.questions) (a : Fin 16) : ‖D x a - E x a‖ ≤ 5 * d := by
    have h := herr x a
    have hr : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Fintype.card_fin, Nat.cast_ofNat, hr] at h
    linarith [hsum x]
  refine ⟨E, hE, hs, fun t ab hab => ?_⟩
  exact losing_trace _ _ _ _ (hD _ _) (hcD _ _) (hE _ _)
    (Measurement.povm_complement_posSemidef _ (hE _) (hs _) _) (hlose t ab hab) (he _ _) (he _ _)

/-- The dimension of a claim on a sound game is bounded quadratically
in the maximum Frobenius error. This includes the zero-dimensional case. -/
theorem dimension_le {γ d : ℝ} (hγ : 0 < γ) (sound : F.Sound γ) (hd : 0 ≤ d)
    (D : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (hD : ∀ x a, (D x a).PosSemidef)
    (hcD : ∀ x a, (1 - D x a).PosSemidef)
    (hsum : ∀ x, ‖(∑ a, D x a) - 1‖ ≤ d)
    (hlose : ∀ t, ∀ ab ∈ F.losing t,
      ‖D (F.question (t, false)) ab.1 * D (F.question (t, true)) ab.2‖ ≤ d) :
    (k : ℝ) ≤ (2816 / γ) ^ 2 * d ^ 2 := by
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero]
    positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have ht : (0 : ℝ) < F.tests := Nat.cast_pos.mpr F.tests_pos
  obtain ⟨E, hE, hs, hp⟩ := exists_measurement F D hD hcD hsum hlose
  have hl := sound k (Nat.pos_of_ne_zero hk) E hE hs
  rw [Fintype.card_fin, Fintype.card_fin, le_div_iff₀ (mul_pos hk' ht)] at hl
  have hupper : F.testTotal E ≤ (F.tests : ℝ) * (256 * (11 * d * Real.sqrt k)) := by
    unfold FiniteGame.testTotal
    calc
      _ ≤ ∑ t : Fin F.tests, ∑ _ ∈ F.losing t, 11 * d * Real.sqrt k :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum (hp t)
      _ ≤ ∑ _ : Fin F.tests, 256 * (11 * d * Real.sqrt k) := by
        apply Finset.sum_le_sum
        intro t _
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((F.losing t).card : ℝ) ≤ 256 := by
          have h : (F.losing t).card ≤ 256 := by
            simpa using Finset.card_le_univ (F.losing t)
          exact_mod_cast h
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsmall : γ * k ≤ 256 * (11 * d * Real.sqrt k) := by
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [show (F.tests : ℝ) * (γ * k) = γ * (k * (F.tests : ℝ)) by ring]
    exact hl.trans hupper
  have hroot : Real.sqrt k ≤ (2816 / γ) * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hk')).mp
    calc
      _ = γ * k := by rw [mul_right_comm, ← sq, Real.sq_sqrt hk'.le, mul_comm]
      _ ≤ _ := hsmall.trans_eq (by ring)
  simpa only [Real.sq_sqrt hk'.le, mul_pow] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2

/-- Each Frobenius error is divided by the square root of the original
dimension N, including when the measurement lives on a smaller corner. -/
theorem mass_le {N : ℕ} (hN : 0 < N) {γ a : ℝ} (hγ : 0 < γ) (sound : F.Sound γ)
    (ha : 0 ≤ a)
    (D : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ)
    (hD : ∀ x b, (D x b).PosSemidef)
    (hcD : ∀ x b, (1 - D x b).PosSemidef)
    (hsum : ∀ x, ‖(∑ b, D x b) - 1‖ / Real.sqrt N ≤ a)
    (hlose : ∀ t, ∀ ab ∈ F.losing t,
      ‖D (F.question (t, false)) ab.1 * D (F.question (t, true)) ab.2‖ / Real.sqrt N ≤ a) :
    (k : ℝ) / N ≤ (2816 / γ) ^ 2 * a ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr := Real.sqrt_pos.mpr hn
  have h := dimension_le F hγ sound (mul_nonneg ha hr.le) D hD hcD
    (fun x => (div_le_iff₀ hr).mp (hsum x))
    (fun t ab h => (div_le_iff₀ hr).mp (hlose t ab h))
  rw [mul_pow a, Real.sq_sqrt hn.le, ← mul_assoc] at h
  exact (div_le_iff₀ hn).mpr h

variable {N : ℕ}

private theorem diagonal_factor (d : Fin N → ℝ) (hd : ∀ i, d i * d i = d i) :
    ∃ r : ℕ, ∃ V : Matrix (Fin N) (Fin r) ℝ, Vᴴ * V = 1 ∧ V * Vᴴ = diagonal d := by
  classical
  let I := {i : Fin N // d i ≠ 0}
  let e := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → Fin N := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let V : Matrix (Fin N) (Fin (Fintype.card I)) ℝ :=
    Matrix.of fun i j => if i = f j then 1 else 0
  refine ⟨_, V, ?_, ?_⟩
  · ext i j
    simp [V, Matrix.mul_apply, Matrix.one_apply, Function.swap, hf.eq_iff, eq_comm]
  · ext i j
    by_cases hi : d i = 0
    · have hne (x : Fin (Fintype.card I)) : i ≠ f x := by
        intro h
        exact (e x).property (by change d (f x) = 0; rw [← h, hi])
      simp [V, Matrix.mul_apply, hne, Matrix.diagonal_apply, hi]
    · have hd1 : d i = 1 := mul_left_cancel₀ hi ((hd i).trans (mul_one _).symm)
      obtain ⟨x,hx⟩ := e.surjective (⟨i,hi⟩ : I)
      have hfx : f x = i := congrArg Subtype.val hx
      rw [Matrix.diagonal_apply, hd1, ← hfx]
      simp only [V, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply, star_trivial,
        hf.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [eq_comm]

/-- A real orthogonal projection has an orthonormal basis for its range.
The number of columns may be zero. -/
theorem projection_factor {B : Matrix (Fin N) (Fin N) ℝ} (hB : Edge.IsProjection B) :
    ∃ r : ℕ, ∃ W : Matrix (Fin N) (Fin r) ℝ, Wᴴ * W = 1 ∧ W * Wᴴ = B := by
  have hH : B.IsHermitian := by simpa [Matrix.IsHermitian] using hB.1
  let U := hH.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ _ U
  let d := hH.eigenvalues
  have hdiag : B = φ (diagonal d) := by simpa [φ, U, d] using hH.spectral_theorem
  have hd : diagonal d * diagonal d = diagonal d := by
    apply φ.injective
    rw [map_mul]
    change φ (diagonal d) * φ (diagonal d) = φ (diagonal d)
    rw [← hdiag, hB.2]
  have hid (i : Fin N) : d i * d i = d i := by
    rw [diagonal_mul_diagonal] at hd
    simpa using congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i i) hd
  obtain ⟨r,V,hV,hVV⟩ := diagonal_factor d hid
  let A : Matrix (Fin N) (Fin N) ℝ := U
  have hA : Aᴴ * A = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self U
  refine ⟨r, A * V, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hV]
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A V Vᴴ, hVV]
    simpa only [φ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hdiag.symm

private theorem support_of_le {B D : Matrix (Fin N) (Fin N) ℝ}
    (hB : Edge.IsProjection B) (hD : D.PosSemidef) (hcD : (B - D).PosSemidef) :
    B * D = D := by
  obtain ⟨R, hR, hRR, _⟩ :=
    Measurement.exists_povm_normalization (fun _ : Unit => D) (fun _ => hD)
  have heq : R * R = D := by simpa using hRR
  have hBstar : (1 - B)ᴴ = 1 - B := by rw [conjTranspose_sub, conjTranspose_one]; simp [hB.1]
  have hb : (1 - B) * B = 0 := by rw [sub_mul, one_mul, hB.2, sub_self]
  have ht := (hcD.mul_mul_conjTranspose_same (1 - B)).trace_nonneg
  rw [hBstar, mul_sub (1 - B) B D, hb, zero_sub, neg_mul, trace_neg, neg_nonneg] at ht
  have hn : ‖(1 - B) * R‖ ^ 2 ≤ 0 := by
    rw [norm_sq, trace_mul_comm, conjTranspose_mul, hBstar, hR.isHermitian.eq,
      ← mul_assoc, mul_assoc (1 - B) R R, heq]
    exact ht
  have hz : (1 - B) * R = 0 := norm_eq_zero.mp
    (le_antisymm (by nlinarith) (norm_nonneg _))
  have hz' : (1 - B) * D = 0 := by rw [← heq, ← mul_assoc, hz, zero_mul]
  rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hz'

private theorem compress_norm (W : Matrix (Fin N) (Fin k) ℝ)
    (X : Matrix (Fin N) (Fin N) ℝ) (hleft : W * Wᴴ * X = X) (hright : X * (W * Wᴴ) = X) :
    ‖Wᴴ * X * W‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc
    _ = (Wᴴ * (Xᴴ * (W * Wᴴ * X)) * W).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hleft, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hright]

/-- The window estimate in the original matrix algebra. Positivity of
D and B − D enforces support on B. The proof chooses a basis of B and
preserves the unnormalized Frobenius errors exactly. -/
theorem projection_mass_le (hN : 0 < N) {γ a : ℝ} (hγ : 0 < γ) (sound : F.Sound γ)
    (ha : 0 ≤ a) {B : Matrix (Fin N) (Fin N) ℝ} (hB : Edge.IsProjection B)
    (D : Fin F.questions → Fin 16 → Matrix (Fin N) (Fin N) ℝ)
    (hD : ∀ x b, (D x b).PosSemidef)
    (hcD : ∀ x b, (B - D x b).PosSemidef)
    (hsum : ∀ x, ‖(∑ b, D x b) - B‖ / Real.sqrt N ≤ a)
    (hlose : ∀ t, ∀ ab ∈ F.losing t,
      ‖D (F.question (t, false)) ab.1 * D (F.question (t, true)) ab.2‖ / Real.sqrt N ≤ a) :
    B.trace / N ≤ (2816 / γ) ^ 2 * a ^ 2 := by
  obtain ⟨k, W, hW, hWW⟩ := projection_factor hB
  have htr : B.trace = k := by
    rw [← hWW, trace_mul_comm, hW, trace_one, Fintype.card_fin]
  have hleft (x b) : B * D x b = D x b := support_of_le hB (hD x b) (hcD x b)
  have hright (x b) : D x b * B = D x b := by
    have h := congrArg Matrix.conjTranspose (hleft x b)
    rw [conjTranspose_mul, (hD x b).isHermitian.eq, show Bᴴ = B by simpa using hB.1] at h
    exact h
  have hnorm (X : Matrix (Fin N) (Fin N) ℝ) (hl : B * X = X) (hr : X * B = X) :
      ‖Wᴴ * X * W‖ = ‖X‖ := compress_norm W X (by rw [hWW, hl]) (by rw [hWW, hr])
  have hI : Wᴴ * B * W = 1 := by
    rw [← hWW, ← Matrix.mul_assoc, hW, Matrix.one_mul, hW]
  rw [htr]
  apply mass_le F hN hγ sound ha (fun x b => Wᴴ * D x b * W)
  · exact fun x b => (hD x b).conjTranspose_mul_mul_same W
  · intro x b
    have h := (hcD x b).conjTranspose_mul_mul_same W
    rw [Matrix.mul_sub, Matrix.sub_mul, hI] at h
    exact h
  · intro x
    have hl : B * ((∑ b, D x b) - B) = (∑ b, D x b) - B := by
      simp only [mul_sub, Finset.mul_sum, hleft, hB.2]
    have hr : ((∑ b, D x b) - B) * B = (∑ b, D x b) - B := by
      simp only [sub_mul, Finset.sum_mul, hright, hB.2]
    have h := hnorm _ hl hr
    rw [Matrix.mul_sub, Matrix.sub_mul, hI, Matrix.mul_sum, Matrix.sum_mul] at h
    rw [h]
    exact hsum x
  · intro t ab hab
    let x := F.question (t, false)
    let y := F.question (t, true)
    have hprod :
        Wᴴ * D x ab.1 * W * (Wᴴ * D y ab.2 * W) = Wᴴ * (D x ab.1 * D y ab.2) * W := by
      calc
        _ = Wᴴ * (D x ab.1 * (W * Wᴴ * D y ab.2)) * W := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWW, hleft]
    have h := hnorm (D x ab.1 * D y ab.2)
      (by rw [← mul_assoc, hleft]) (by rw [mul_assoc, hright])
    rw [hprod, h]
    exact hlose t ab hab

private theorem projection_product_sq {P Q : Matrix (Fin k) (Fin k) ℝ}
    (hP : Edge.IsProjection P) (hQ : Edge.IsProjection Q) :
    ‖P * Q‖ ^ 2 = (P * Q).trace := by
  rw [norm_sq, conjTranspose_mul, show Pᴴ = P by simpa using hP.1,
    show Qᴴ = Q by simpa using hQ.1]
  rw [← mul_assoc, mul_assoc Q P P, hP.2, trace_mul_comm,
    ← mul_assoc, hQ.2, trace_mul_comm]

/-- On a perfect stage the finite strategy satisfies all losing products
exactly, even for repeated tests or repeated answer occurrences. -/
theorem perfect_products (h : F.Perfect) :
    ∃ k : ℕ, 0 < k ∧ ∃ P : Fin F.questions → Fin 16 → Matrix (Fin k) (Fin k) ℝ,
      (∀ x b, Edge.IsProjection (P x b)) ∧ (∀ x, (∑ b, P x b) = 1) ∧
      (∀ x b c, b ≠ c → P x b * P x c = 0) ∧
      ∀ t, ∀ ab ∈ F.losing t, P (F.question (t, false)) ab.1 *
        P (F.question (t, true)) ab.2 = 0 := by
  obtain ⟨k, hk, P, hp, hs, hz⟩ := h
  have hnon (x y b c) : 0 ≤ (P x b * P y c).trace :=
    (sq_nonneg _).trans_eq (projection_product_sq (hp x b) (hp y c))
  have hzero (x y b c) (htr : (P x b * P y c).trace = 0) : P x b * P y c = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((projection_product_sq (hp x b) (hp y c)).trans htr))
  refine ⟨k, hk, P, hp, hs, ?_, ?_⟩
  · intro x b c hbc
    have hsum : ∑ i ∈ Finset.univ.erase b, (P x b * P x i).trace = 0 := by
      have hh := Finset.sum_erase_add (s := Finset.univ)
        (fun i => (P x b * P x i).trace) (Finset.mem_univ b)
      have hfull : (∑ i, (P x b * P x i).trace) = (P x b).trace := by
        rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, mul_one]
      rw [hfull, (hp x b).2] at hh
      exact add_right_cancel (hh.trans (zero_add _).symm)
    exact hzero _ _ _ _ ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon x x b i)).mp
      hsum c (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩))
  · intro t ab hab
    unfold FiniteGame.testTotal at hz
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ => Finset.sum_nonneg fun ab _ =>
        hnon (F.question (t, false)) (F.question (t, true)) ab.1 ab.2)).mp hz t (Finset.mem_univ _)
    apply hzero
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun ab _ => hnon (F.question (t, false)) (F.question (t, true)) ab.1 ab.2)).mp hrow ab hab

end Networks.Window

#print axioms Networks.Window.projection_mass_le
#print axioms Networks.Window.perfect_products
