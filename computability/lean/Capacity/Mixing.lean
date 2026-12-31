import Capacity.Ties
import Capacity.TwirlDistance

/-! The signed objective and the penalties for mixing repetition blocks. -/

namespace Capacity.Mixing

open Matrix Edge Register Twirl
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι J : Type*} [Fintype ι] [Fintype J]

private theorem tau_add (P Q : Matrix ι ι ℝ) : Edge.tau (P + Q) = Edge.tau P + Edge.tau Q := by
  rw [Edge.tau, trace_add, add_div]
  rfl

private theorem tau_sub (P Q : Matrix ι ι ℝ) : Edge.tau (P - Q) = Edge.tau P - Edge.tau Q := by
  rw [Edge.tau, trace_sub, sub_div]
  rfl

private theorem tau_smul (t : ℝ) (P : Matrix ι ι ℝ) : Edge.tau (t • P) = t * Edge.tau P := by
  simp only [Edge.tau, trace_smul, smul_eq_mul, mul_div_assoc]

private theorem tau_mul_comm (P Q : Matrix ι ι ℝ) :
    Edge.tau (P * Q) = Edge.tau (Q * P) := by
  rw [Edge.tau, Edge.tau, trace_mul_comm]

theorem sqNorm_frobeniusSq (H : Matrix ι ι ℝ) :
    Edge.sqNorm H = frobeniusSq H / (Fintype.card ι : ℝ) := by
  unfold Edge.sqNorm Edge.tau frobeniusSq
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem trace_pair (H Q : Matrix ι ι ℝ) :
    (Hᵀ * Q).trace = frobeniusPair H Q := by
  simp only [frobeniusPair, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_transpose (H : Matrix ι ι ℝ) :
    Tangent.frobSq Hᵀ = Tangent.frobSq H := by
  rw [Tangent.frobSq, transpose_transpose, trace_mul_comm]
  rfl

private theorem norm_transpose [DecidableEq ι] (N : Matrix ι ι ℝ) : ‖Nᵀ‖ = ‖N‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private theorem frobSq_sandwich_le [DecidableEq ι] (N H : Matrix ι ι ℝ) (hN : ‖N‖ ≤ 1) :
    Tangent.frobSq (N * H * Nᵀ) ≤ Tangent.frobSq H := by
  have left (M : Matrix ι ι ℝ) : Tangent.frobSq (N * M) ≤ Tangent.frobSq M := by
    refine (Tangent.frob_mul_le N M).trans ?_
    exact mul_le_of_le_one_left (Tangent.nonneg M) (by nlinarith [norm_nonneg N])
  calc
    _ = Tangent.frobSq (N * (N * H)ᵀ) := by
      rw [← frobSq_transpose (N * H * Nᵀ), transpose_mul, transpose_transpose]
    _ ≤ Tangent.frobSq (N * H)ᵀ := left _
    _ = Tangent.frobSq (N * H) := frobSq_transpose _
    _ ≤ _ := left _

private theorem abs_tau_quadratic_le [DecidableEq ι] (H N : Matrix ι ι ℝ)
    (hs : Hᵀ = H) (hN : ‖N‖ ≤ 1) :
    |Edge.tau (H * N * H * Nᵀ)| ≤ Edge.sqNorm H := by
  let C := N * H * Nᵀ
  have hC : Tangent.frobSq C ≤ Tangent.frobSq H := frobSq_sandwich_le N H hN
  have hcross : (Cᵀ * H).trace = (Hᵀ * C).trace := by
    rw [← trace_transpose (Cᵀ * H), transpose_mul, transpose_transpose]
  have hplus := Tangent.nonneg (H + C)
  have hminus := Tangent.nonneg (H - C)
  simp only [Tangent.frobSq, transpose_add, add_mul, mul_add, trace_add, hcross] at hplus
  simp only [Tangent.frobSq, transpose_sub, sub_mul, mul_sub, trace_sub, hcross] at hminus
  have htr : |(Hᵀ * C).trace| ≤ (Hᵀ * H).trace := abs_le.mpr ⟨by
    linarith [show (Cᵀ * C).trace ≤ (Hᵀ * H).trace from hC], by
    linarith [show (Cᵀ * C).trace ≤ (Hᵀ * H).trace from hC]⟩
  have hn : |(Fintype.card ι : ℝ)| = Fintype.card ι := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hs] at htr
  simpa only [Edge.sqNorm, Edge.tau, abs_div, hn, hs, mul_assoc, C] using
    div_le_div_of_nonneg_right htr (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))

private theorem objective_difference [DecidableEq ι]
    (a : ℝ) (U P X : Matrix ι ι ℝ) (N : J → Matrix ι ι ℝ) (positive : J → Bool)
    (hU : Edge.tau (U * (P - X)) = 0)
    (hleft : ∀ j, Edge.tau ((P - X) * (N j * X * (N j)ᵀ)) = 0)
    (hright : ∀ j, Edge.tau ((P - X) * ((N j)ᵀ * X * N j)) = 0) :
    Ties.objective a U P N positive - Ties.objective a U X N positive =
      ∑ j, 2 * Ties.sign (positive j) *
        Edge.tau ((P - X) * N j * (P - X) * (N j)ᵀ) := by
  let H := P - X
  have he : P = X + H := by dsimp [H]; abel
  have hlin : Edge.tau (U * P) = Edge.tau (U * X) := by
    rw [he, mul_add, tau_add, hU, add_zero]
  have hterm (j : J) : Edge.tau (P * N j * P * (N j)ᵀ) =
      Edge.tau (X * N j * X * (N j)ᵀ) + Edge.tau (H * N j * H * (N j)ᵀ) := by
    have hc₁ : Edge.tau (H * N j * X * (N j)ᵀ) = 0 := by
      simpa only [mul_assoc, H] using hleft j
    have hc₂ : Edge.tau (X * N j * H * (N j)ᵀ) = 0 := by
      rw [mul_assoc (X * N j), tau_mul_comm (X * N j)]
      simpa only [mul_assoc, H] using hright j
    rw [he]
    simp only [add_mul, mul_add, tau_add, hc₁, hc₂, add_zero, zero_add]
  simp only [Ties.objective, hlin, hterm, mul_add, Finset.sum_add_distrib]
  change _ = ∑ j, 2 * Ties.sign (positive j) * Edge.tau (H * N j * H * (N j)ᵀ)
  abel

/-- If the field and the two sandwiches of the base point pair to zero with the
residual, the signed score can increase only by its quadratic remainder. -/
theorem objective_difference_le [DecidableEq ι]
    (a : ℝ) (U P X : Matrix ι ι ℝ) (N : J → Matrix ι ι ℝ) (positive : J → Bool)
    (hs : Pᵀ = P) (hX : Xᵀ = X) (hN : ∀ j, ‖N j‖ ≤ 1)
    (hU : frobeniusPair (P - X) U = 0)
    (hleft : ∀ j, frobeniusPair (P - X) (N j * X * (N j)ᵀ) = 0)
    (hright : ∀ j, frobeniusPair (P - X) ((N j)ᵀ * X * N j) = 0) :
    Ties.objective a U P N positive - Ties.objective a U X N positive ≤
      2 * Fintype.card J * Edge.sqNorm (P - X) := by
  have hH : (P - X)ᵀ = P - X := by rw [transpose_sub, hs, hX]
  have hz (Y : Matrix ι ι ℝ) (hY : frobeniusPair (P - X) Y = 0) :
      Edge.tau ((P - X) * Y) = 0 := by
    rw [Edge.tau, ← hH, trace_pair, hY, zero_div]
  rw [objective_difference a U P X N positive
    (by rw [tau_mul_comm]; exact hz U hU) (fun j => hz _ (hleft j)) (fun j => hz _ (hright j))]
  rw [mul_comm (2 : ℝ) _, mul_assoc, ← nsmul_eq_mul]
  change _ ≤ (Finset.univ : Finset J).card • (2 * Edge.sqNorm (P - X))
  rw [← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have hquad := abs_tau_quadratic_le (P - X) (N j) hH (hN j)
  cases positive j
  · simp only [Ties.sign, Bool.false_eq_true, ↓reduceIte]
    linarith [(abs_le.mp hquad).1]
  · simp only [Ties.sign, ↓reduceIte, mul_one]
    linarith [(abs_le.mp hquad).2]

/-- The operator norm of a partial permutation matrix is at most one. -/
theorem partialMatrix_norm_le [DecidableEq ι] (f : ι ≃. ι) :
    ‖(f.toMatrix : Matrix ι ι ℝ)‖ ≤ 1 := by
  let d : ι → ℝ := fun i => (f.symm i).casesOn 0 fun _ => 1
  have he : (f.toMatrix : Matrix ι ι ℝ)ᴴ * f.toMatrix = Matrix.diagonal d := by
    rw [conjTranspose_eq_transpose_of_trivial, ← PEquiv.toMatrix_symm]
    ext i j
    rw [PEquiv.toMatrix_mul_apply]
    cases h : f.symm i with
    | none => simp [h, d, Matrix.diagonal_apply]
    | some k =>
      have hk : f k = some i := f.eq_some_iff.mp h
      simp [h, hk, d, Matrix.diagonal_apply]
  have hd : ‖d‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
    cases h : f.symm i <;> simp [d, h]
  rw [← l2_opNorm_diagonal, ← he, l2_opNorm_conjTranspose_mul_self] at hd
  nlinarith [norm_nonneg (f.toMatrix : Matrix ι ι ℝ)]

section Register

variable {I A K : Type*} [Fintype I] [Fintype A] [Fintype K]
variable [DecidableEq I] [DecidableEq A] [DecidableEq K]

local notation "Idx" => I × A × K
local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

private theorem optionProd_eq_some {L B : Type*} (o : Option L) (u v : B) (j : L) :
    o.map (fun i => (i, u)) = some (j, v) ↔ o = some j ∧ u = v := by
  cases o <;> simp

/-- Apply the partial permutation on sites and preserve both other coordinates. -/
def liftPartial (f : I ≃. I) : Idx ≃. Idx where
  toFun p := (f p.1).map fun i => (i, p.2)
  invFun p := (f.symm p.1).map fun i => (i, p.2)
  inv := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp only [optionProd_eq_some, f.eq_some_iff, eq_comm (a := v)]

/-- The repeated lift of a partial permutation matrix on the sites. -/
def liftedCoupling (f : I ≃. I) : Mat :=
  (liftPartial f).toMatrix

omit [Fintype I] [Fintype A] [Fintype K] in
theorem liftedCoupling_apply (f : I ≃. I) (p q : Idx) :
    liftedCoupling f p q = if f p.1 = some q.1 ∧ p.2 = q.2 then 1 else 0 := by
  simp only [liftedCoupling, PEquiv.toMatrix_apply, Option.mem_def]
  exact if_congr (optionProd_eq_some _ _ _ _) rfl rfl

theorem liftedCoupling_norm_le (f : I ≃. I) : ‖(liftedCoupling f : Mat)‖ ≤ 1 :=
  partialMatrix_norm_le (liftPartial f)

omit [Fintype I] [Fintype A] [Fintype K] in
theorem liftedCoupling_transpose (f : I ≃. I) :
    (liftedCoupling f : Mat)ᵀ = liftedCoupling f.symm := by
  rw [liftedCoupling, ← PEquiv.toMatrix_symm]
  rfl

/-- A partial permutation sandwich preserves the repeated register subspace. -/
theorem liftedCoupling_sandwich (f : I ≃. I) (D : I → I → Matrix K K ℝ) :
    liftedCoupling f * Register.registerMatrix (A := A) D * (liftedCoupling f)ᵀ =
      Register.registerMatrix (A := A) (fun i _ => (f i).casesOn 0 fun j => D j j) := by
  rw [mul_assoc, liftedCoupling_transpose, liftedCoupling, liftedCoupling]
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  rw [PEquiv.toMatrix_mul_apply]
  change ((f i).map (fun u => (u, a, x))).casesOn (motive := fun _ => ℝ) 0
    (fun p => (Register.registerMatrix (A := A) D * (liftPartial (A := A) (K := K) f.symm).toMatrix : Mat) p (j, b, y)) = _
  cases hi : f i with
  | none => simp [hi, Register.registerMatrix]
  | some u =>
    simp only [Option.map_some]
    rw [PEquiv.mul_toMatrix_apply]
    change ((f j).map (fun v => (v, b, y))).casesOn (motive := fun _ => ℝ) 0
      (fun q => Register.registerMatrix D (u, a, x) q) = _
    cases hj : f j with
    | none =>
      have hne : i ≠ j := by rintro rfl; rw [hi] at hj; contradiction
      simp [hne, Register.registerMatrix]
    | some v =>
      have huv : u = v ↔ i = j := by
        constructor
        · rintro rfl
          exact Option.some.inj ((f.eq_some_iff.mpr hi).symm.trans (f.eq_some_iff.mpr hj))
        · rintro rfl
          exact Option.some.inj (hi.symm.trans hj)
      simp [hi, Register.registerMatrix, huv]

/-- The site field has constant coefficients across each site's repeated blocks. -/
def registerField (u : I → ℝ) : Mat :=
  Register.registerMatrix (fun i _ => u i • (1 : Matrix K K ℝ))

omit [Fintype I] [Fintype A] [Fintype K] in
theorem registerField_eq_diagonal (u : I → ℝ) :
    (registerField u : Mat) = Matrix.diagonal (fun p => u p.1) := by
  ext ⟨i, a, x⟩ ⟨j, b, y⟩
  by_cases h : i = j ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [registerField, Register.registerMatrix, Matrix.one_apply, Matrix.diagonal_apply]
  · have hne : (i, a, x) ≠ (j, b, y) := fun hpq => h
      ⟨congrArg Prod.fst hpq, congrArg (Prod.fst ∘ Prod.snd) hpq⟩
    simp [registerField, Register.registerMatrix, h, Matrix.diagonal_apply_ne _ hne]

/-- The extension bound for the repeated partial permutation objective. -/
theorem register_objective_difference_le (a : ℝ) (u : I → ℝ)
    (P : Mat) (D : I → I → Matrix K K ℝ) (f : J → I ≃. I) (positive : J → Bool)
    (hP : Pᵀ = P) (hX : (Register.registerMatrix (A := A) D).PosSemidef)
    (horth : ∀ B : I → I → Matrix K K ℝ,
      frobeniusPair (P - Register.registerMatrix D) (Register.registerMatrix B) = 0) :
    let X : Mat := Register.registerMatrix D
    let N : J → Mat := fun j => liftedCoupling (f j)
    Ties.objective a (registerField u) P N positive -
      Ties.objective a (registerField u) X N positive ≤
      2 * Fintype.card J * Edge.sqNorm (P - X) := by
  have hs : (Register.registerMatrix (A := A) D)ᵀ = Register.registerMatrix D := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hX.isHermitian.eq
  apply objective_difference_le a _ P _ _ positive hP hs
  · exact fun j => liftedCoupling_norm_le (f j)
  · exact horth _
  · intro j
    rw [liftedCoupling_sandwich]
    exact horth _
  · intro j
    have he := liftedCoupling_sandwich (A := A) (f j).symm D
    rw [liftedCoupling_transpose, PEquiv.symm_symm] at he
    rw [liftedCoupling_transpose, he]
    exact horth _

end Register


section Penalty

variable [DecidableEq ι]

/-- The diagonal projection selecting the coordinates with positive sign. -/
def signProjection (w : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => (1 + w i) / 2

omit [Fintype ι] in
theorem signProjection_entry (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) (i j : ι) :
    signProjection w i j = 0 ∨ signProjection w i j = 1 := by
  by_cases h : i = j
  · subst j
    rcases hw i with hw | hw <;> simp [signProjection, hw]
  · simp [signProjection, Matrix.diagonal_apply_ne _ h]

theorem signProjection_isProjection (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    Edge.IsProjection (signProjection w) := by
  constructor
  · exact Matrix.diagonal_transpose _
  · unfold signProjection
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rcases hw i with hi | hi <;> simp [hi]

omit [Fintype ι] in
theorem diagonal_eq_signProjection (w : ι → ℝ) :
    Matrix.diagonal w = (2 : ℝ) • signProjection w - 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [signProjection]
    ring
  · simp [signProjection, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

omit [DecidableEq ι] in
private theorem sqNorm_smul (t : ℝ) (P : Matrix ι ι ℝ) :
    Edge.sqNorm (t • P) = t ^ 2 * Edge.sqNorm P := by
  simp only [Edge.sqNorm, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, tau_smul, pow_two]
  ring

/-- A sign commutator contributes one linear term and one positive quadratic term. -/
theorem sign_commutator_sq (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (P : Matrix ι ι ℝ) (hP : Edge.IsProjection P) :
    Edge.sqNorm (Matrix.diagonal w * P - P * Matrix.diagonal w) =
      8 * Edge.tau (signProjection w * P) -
        8 * Edge.tau (P * signProjection w * P * (signProjection w)ᵀ) := by
  let R := signProjection w
  have hR : Edge.IsProjection R := signProjection_isProjection w hw
  have he : Matrix.diagonal w * P - P * Matrix.diagonal w = (2 : ℝ) • (R * P - P * R) := by
    rw [diagonal_eq_signProjection w, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_sub]
    change 2 • (R * P) - P - (2 • (P * R) - P) = _
    abel
  have hx := Edge.edge_expand P R P hP hP
  simp only [Edge.edgeSq, mul_neg, neg_mul, neg_sub_neg] at hx
  change _ = 8 * Edge.tau (R * P) - 8 * Edge.tau (P * R * P * Rᵀ)
  rw [he, sqNorm_smul, hx]
  simp only [hR.1, mul_assoc P R R, hR.2, tau_mul_comm P R]
  ring

/-- The squared distance to an orthogonal conjugate is twice the trace minus
twice the quadratic trace against the conjugating matrix. -/
theorem conjugation_distance_sq (P V : Matrix ι ι ℝ)
    (hP : Edge.IsProjection P) (hV : Vᵀ * V = 1) :
    Edge.sqNorm (P - V * P * Vᵀ) = 2 * Edge.tau P - 2 * Edge.tau (P * V * P * Vᵀ) := by
  let Q := V * P * Vᵀ
  have hQ : Edge.IsProjection Q := by
    constructor
    · simp [Q, transpose_mul, hP.1, mul_assoc]
    · dsimp [Q]
      calc
        _ = V * P * (Vᵀ * V) * P * Vᵀ := by simp only [mul_assoc]
        _ = _ := by rw [hV, mul_one, mul_assoc V P P, hP.2]
  have htrace : Edge.tau Q = Edge.tau P := by
    change Edge.tau (V * P * Vᵀ) = Edge.tau P
    rw [tau_mul_comm (V * P), ← mul_assoc, hV, one_mul]
  have hc : Edge.tau (P * Q) = Edge.tau (P * V * P * Vᵀ) := by simp only [Q, mul_assoc]
  calc
    _ = Edge.sqNorm (P - Q) := rfl
    _ = _ := by
      simp only [Edge.sqNorm, transpose_sub, hP.1, hQ.1, sub_mul, mul_sub, hP.2, hQ.2,
        tau_sub, tau_mul_comm Q P, hc, htrace]
      ring

/-- The energy of the permutation comparisons and the sign commutator. -/
def penaltyEnergy {L : Type*} [Fintype L] (V : L → Matrix ι ι ℝ)
    (W P : Matrix ι ι ℝ) : ℝ :=
  (∑ g, Edge.sqNorm (P - V g * P * (V g)ᵀ)) + Edge.sqNorm (W * P - P * W)

/-- The extra couplings are the scaled permutations and the scaled sign projection. -/
def penalizedCouplings {L : Type*} (h : ℝ) (N : J → Matrix ι ι ℝ)
    (V : L → Matrix ι ι ℝ) (R : Matrix ι ι ℝ) : J ⊕ (L ⊕ Unit) → Matrix ι ι ℝ :=
  Sum.elim N (Sum.elim (fun g => h • V g) (fun _ => (2 * h) • R))

def penalizedSigns {L : Type*} (positive : J → Bool) : J ⊕ (L ⊕ Unit) → Bool :=
  Sum.elim positive fun _ => true

/-- Subtracting the symmetry penalty still gives an objective of the signed form. -/
theorem penalized_expansion {L : Type*} [Fintype L]
    (a h : ℝ) (U P : Matrix ι ι ℝ) (N : J → Matrix ι ι ℝ) (positive : J → Bool)
    (V : L → Matrix ι ι ℝ) (w : ι → ℝ) (hP : Edge.IsProjection P)
    (hV : ∀ g, (V g)ᵀ * V g = 1) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    Ties.objective a U P N positive - h ^ 2 * penaltyEnergy V (Matrix.diagonal w) P =
      Ties.objective a
        (U - (2 * h ^ 2 * Fintype.card L) • 1 - (8 * h ^ 2) • signProjection w) P
        (penalizedCouplings h N V (signProjection w)) (penalizedSigns positive) := by
  have hscale (t : ℝ) (M : Matrix ι ι ℝ) :
      Edge.tau (P * (t • M) * P * (t • M)ᵀ) =
        t ^ 2 * Edge.tau (P * M * P * Mᵀ) := by
    simp only [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, tau_smul, pow_two]
    ring
  let R := signProjection w
  let B := penalizedCouplings h N V R
  let signs : J ⊕ (L ⊕ Unit) → Bool := penalizedSigns positive
  have hextra :
      (∑ j, 2 * Ties.sign (signs j) * Edge.tau (P * B j * P * (B j)ᵀ)) =
      (∑ j, 2 * Ties.sign (positive j) * Edge.tau (P * N j * P * (N j)ᵀ)) +
        (2 * h ^ 2 * ∑ g, Edge.tau (P * V g * P * (V g)ᵀ)) +
        8 * h ^ 2 * Edge.tau (P * R * P * Rᵀ) := by
    simp only [B, signs, penalizedCouplings, penalizedSigns, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Ties.sign, ↓reduceIte, mul_one, hscale,
      ← Finset.mul_sum, Fintype.sum_unique]
    ring_nf; ac_rfl
  change _ = Ties.objective a
    (U - (2 * h ^ 2 * Fintype.card L) • 1 - (8 * h ^ 2) • R) P B signs
  have hsum : (∑ g, Edge.sqNorm (P - V g * P * (V g)ᵀ)) =
      (Fintype.card L : ℝ) * (2 * Edge.tau P) -
        2 * ∑ g, Edge.tau (P * V g * P * (V g)ᵀ) := by
    simp only [fun g => conjugation_distance_sq P (V g) hP (hV g),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ]
  simp only [Ties.objective, hextra, penaltyEnergy, hsum, sign_commutator_sq w hw P hP,
    sub_mul, Matrix.smul_mul, one_mul, tau_sub, tau_smul]
  change _ = _
  ring


omit [DecidableEq ι] in
/-- A penalty coefficient dominating the extension bound gives the base-point bound. -/
theorem penalized_le {L : Type*} [Fintype L]
    (a h C : ℝ) (U P X : Matrix ι ι ℝ) (N : J → Matrix ι ι ℝ) (positive : J → Bool)
    (V : L → Matrix ι ι ℝ) (W : Matrix ι ι ℝ)
    (hext : Ties.objective a U P N positive - Ties.objective a U X N positive ≤
      2 * Fintype.card J * Edge.sqNorm (P - X))
    (hdist : Edge.sqNorm (P - X) ≤ C * penaltyEnergy V W P)
    (hh : 2 * Fintype.card J * C ≤ h ^ 2) :
    Ties.objective a U P N positive - h ^ 2 * penaltyEnergy V W P ≤
      Ties.objective a U X N positive := by
  have hn (H : Matrix ι ι ℝ) : 0 ≤ Edge.sqNorm H := by
    rw [sqNorm_frobeniusSq]
    exact div_nonneg (by unfold frobeniusSq; positivity) (Nat.cast_nonneg _)
  have he : 0 ≤ penaltyEnergy V W P :=
    add_nonneg (Finset.sum_nonneg fun _ _ => hn _) (hn _)
  have hb : 2 * Fintype.card J * Edge.sqNorm (P - X) ≤ h ^ 2 * penaltyEnergy V W P := calc
    _ ≤ (2 * Fintype.card J * C) * penaltyEnergy V W P := by
      rw [mul_assoc (2 * (Fintype.card J : ℝ)) C]
      exact mul_le_mul_of_nonneg_left hdist
        (show 0 ≤ (2 : ℝ) * (Fintype.card J : ℝ) from mul_nonneg zero_le_two (Nat.cast_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right hh he
  linarith

end Penalty

section RegisterPenalty

variable {I A K G : Type*} [Fintype I] [Fintype A] [Fintype K]
variable [DecidableEq I] [DecidableEq A] [DecidableEq K] [Group G]

local notation "Mat" => Matrix (I × A × K) (I × A × K) ℝ

/-- The permutation matrix on the repetition coordinate. -/
def repetitionCoupling (ρ : G →* Equiv.Perm A) (g : G) : Mat :=
  (repetitionPerm (ρ g)).permMatrix ℝ

theorem repetitionCoupling_orthogonal (ρ : G →* Equiv.Perm A) (g : G) :
    (repetitionCoupling ρ g : Mat)ᵀ * repetitionCoupling ρ g = 1 := by
  unfold repetitionCoupling
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem penaltyEnergy_eq_blockEnergy (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (P : Mat) :
    penaltyEnergy (fun g : S => repetitionCoupling ρ g) (signMatrix w) P =
      Register.blockEnergy ρ S w P / (Fintype.card (I × A × K) : ℝ) := by
  unfold penaltyEnergy Register.blockEnergy
  simp only [repetitionCoupling, ← permute_eq_conjugation, sqNorm_frobeniusSq,
    Finset.sum_div, add_div]
  rw [S.sum_coe_sort (fun g => frobeniusSq (P - permute ρ g P) /
    (Fintype.card (I × A × K) : ℝ))]

/-- Every symmetry test vanishes on the repeated register blocks. -/
theorem penaltyEnergy_registerMatrix (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (D : I → I → Matrix K K ℝ) :
    penaltyEnergy (fun g : S => repetitionCoupling (I := I) (K := K) ρ g)
      (signMatrix w) (Register.registerMatrix D) = 0 := by
  have hc : signMatrix w * Register.registerMatrix (A := A) D =
      Register.registerMatrix D * signMatrix w := by
    ext ⟨i, a, x⟩ ⟨j, b, y⟩
    simp only [signMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Register.registerMatrix]
    by_cases h : i = j ∧ a = b
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, ↓reduceIte]
      exact mul_comm _ _
    · simp [h]
  rw [penaltyEnergy_eq_blockEnergy]
  simp [Register.blockEnergy, permute_registerMatrix, hc, frobeniusSq]

/-- The distance estimate and orthogonality certificate bound the penalized
score by the score of its repeated diagonal blocks. -/
theorem register_penalized_le (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (a h C : ℝ) (u : I → ℝ) (P : Mat)
    (D : I → I → Matrix K K ℝ) (f : J → I ≃. I) (positive : J → Bool)
    (hP : Pᵀ = P) (hX : (Register.registerMatrix (A := A) D).PosSemidef)
    (horth : ∀ B : I → I → Matrix K K ℝ,
      frobeniusPair (P - Register.registerMatrix D) (Register.registerMatrix B) = 0)
    (hdist : frobeniusSq (P - Register.registerMatrix D) ≤ C * Register.blockEnergy ρ S w P)
    (hh : 2 * Fintype.card J * C ≤ h ^ 2) :
    let N : J → Mat := fun j => liftedCoupling (f j)
    Ties.objective a (registerField u) P N positive -
      h ^ 2 * penaltyEnergy (fun g : S => repetitionCoupling ρ g) (signMatrix w) P ≤
      Ties.objective a (registerField u) (Register.registerMatrix D) N positive := by
  refine penalized_le a h C _ P _ _ positive _ _ ?_ ?_ hh
  · exact register_objective_difference_le a u P D f positive hP hX horth
  · rw [sqNorm_frobeniusSq, penaltyEnergy_eq_blockEnergy, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdist (Nat.cast_nonneg _)

/-- The diagonal field in the expanded register penalty. -/
def penalizedRegisterField (h : ℝ) (s : ℕ) (u : I → ℝ) (w : I → A → ℝ) : Mat :=
  registerField u - (2 * h ^ 2 * s) • 1 -
    (8 * h ^ 2) • signProjection (fun (i, a, _) => w i a)

/-- The scaled partial permutation matrices in the expanded register penalty. -/
def penalizedRegisterCouplings (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (h : ℝ) (f : J → I ≃. I) : J ⊕ (S ⊕ Unit) → Mat :=
  penalizedCouplings h (fun j => liftedCoupling (f j)) (fun g : S => repetitionCoupling ρ g)
    (signProjection fun (i, a, _) => w i a)

/-- The signed register objective is exactly the original objective minus the
normalized block energy times the penalty coefficient. -/
theorem register_penalized_expansion (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (a h : ℝ) (u : I → ℝ) (P : Mat) (f : J → I ≃. I) (positive : J → Bool)
    (hP : Edge.IsProjection P) :
    Ties.objective a (registerField u) P (fun j => liftedCoupling (f j)) positive -
      h ^ 2 * penaltyEnergy (fun g : S => repetitionCoupling ρ g) (signMatrix w) P =
      Ties.objective a (penalizedRegisterField h S.card u w) P
        (penalizedRegisterCouplings ρ S w h f) (penalizedSigns positive) := by
  simpa only [signMatrix, Fintype.card_coe, penalizedRegisterField, penalizedRegisterCouplings] using
    penalized_expansion a h (registerField u) P (fun j => liftedCoupling (f j)) positive
      (fun g : S => repetitionCoupling ρ g) (fun (i, a, _) => w i a) hP
      (fun g => repetitionCoupling_orthogonal ρ g) fun (i, a, _) => hw i a

/-- On a register projection the added terms leave the score unchanged. -/
theorem register_penalized_eq (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (a h : ℝ) (u : I → ℝ) (D : I → I → Matrix K K ℝ)
    (f : J → I ≃. I) (positive : J → Bool)
    (hX : Edge.IsProjection (Register.registerMatrix (A := A) D)) :
    let X : Mat := Register.registerMatrix D
    Ties.objective a (penalizedRegisterField h S.card u w) X
      (penalizedRegisterCouplings ρ S w h f) (penalizedSigns positive) =
      Ties.objective a (registerField u) X (fun j => liftedCoupling (f j)) positive := by
  dsimp only
  rw [← register_penalized_expansion ρ S w hw a h u _ f positive hX,
    penaltyEnergy_registerMatrix, mul_zero, sub_zero]

/-- A block-distance certificate bounds the expanded signed register objective. -/
theorem register_penalized_objective_le (ρ : G →* Equiv.Perm A) (S : Finset G)
    (w : I → A → ℝ) (hw : ∀ i a, w i a = 1 ∨ w i a = -1)
    (a h C : ℝ) (u : I → ℝ) (P : Mat) (D : I → I → Matrix K K ℝ)
    (f : J → I ≃. I) (positive : J → Bool)
    (hP : Edge.IsProjection P) (hX : (Register.registerMatrix (A := A) D).PosSemidef)
    (horth : ∀ B : I → I → Matrix K K ℝ,
      frobeniusPair (P - Register.registerMatrix D) (Register.registerMatrix B) = 0)
    (hdist : frobeniusSq (P - Register.registerMatrix D) ≤ C * Register.blockEnergy ρ S w P)
    (hh : 2 * Fintype.card J * C ≤ h ^ 2) :
    Ties.objective a (penalizedRegisterField h S.card u w) P
      (penalizedRegisterCouplings ρ S w h f) (penalizedSigns positive) ≤
      Ties.objective a (registerField u) (Register.registerMatrix (A := A) D)
        (fun j => liftedCoupling (f j)) positive := by
  rw [← register_penalized_expansion ρ S w hw a h u P f positive hP]
  exact register_penalized_le ρ S w a h C u P D f positive hP.1 hX horth hdist hh

end RegisterPenalty

end

end Capacity.Mixing
