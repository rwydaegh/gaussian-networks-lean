import Networks.MatrixForbiddenCover
import Networks.MatrixForbiddenRefine
import Networks.MatrixPrinted
import Networks.MatrixRepair

/-! The aggregate trace bound for forbidden words in a clock level. -/

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open Matrix Networks.MatrixClock Networks.MatrixRoundWords Networks.MatrixBlocks

namespace Networks.MatrixForbidden

variable {N m : ℕ}

open MatrixPrinted (decoded)

private theorem orthogonal_pow (J : Mat N) (hJ : Jᵀ * J = 1) (i : ℕ) :
    (Jᵀ ^ i) * J ^ i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ Jᵀ, pow_succ' J]
    calc
      _ = Jᵀ ^ i * ((Jᵀ * J) * J ^ i) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.one_mul, ih]

theorem decoded_projection {D J : Mat N} (hD : Capacity.Edge.IsProjection D)
    (hJ : Jᵀ * J = 1) (i : ℕ) : Capacity.Edge.IsProjection (decoded D J i) := by
  constructor
  · simp only [decoded, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_transpose,
      hD.1, Matrix.mul_assoc]
  · have h := mul_eq_one_comm.mp (orthogonal_pow J hJ i)
    unfold decoded
    calc
      _ = Jᵀ ^ i * (D * ((J ^ i * Jᵀ ^ i) * D)) * J ^ i := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.one_mul, hD.2]

private theorem orthogonal_contraction {J : Mat N} (hJ : Jᵀ * J = 1) : Contraction J := by
  unfold Contraction
  have hs : Jᴴ * J = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hJ
  have h := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [hs] at h
  change opNorm (1 : Mat N) = opNorm J * opNorm J at h
  have hu : opNorm (1 : Mat N) ≤ 1 := contraction_one
  nlinarith [opNorm_nonneg J]

private theorem decoded_commutator {X D J : Mat N} (hX : Capacity.Edge.IsProjection X)
    (hD : Capacity.Edge.IsProjection D) (hJ : Contraction J) {e : ℝ}
    (hJD : ‖X * D - D * X‖ ≤ e) (hJJ : ‖X * J - J * X‖ ≤ e) (i : ℕ) :
    ‖X * decoded D J i - decoded D J i * X‖ ≤ (2 * (i : ℝ) + 1) * e := by
  have ht : ‖X * Jᵀ - Jᵀ * X‖ ≤ e := by
    calc
      _ = ‖(J * X - X * J)ᵀ‖ := by rw [transpose_sub, transpose_mul, transpose_mul, hX.1]
      _ = ‖X * J - J * X‖ := by rw [frobenius_norm_transpose, norm_sub_rev]
      _ ≤ _ := hJJ
  have hDX : ‖D * X - X * D‖ ≤ e := by
    rw [norm_sub_rev (D * X)]
    exact hJD
  have htX : ‖Jᵀ * X - X * Jᵀ‖ ≤ e := by
    rw [norm_sub_rev (Jᵀ * X)]
    exact ht
  have hJX : ‖(Jᵀ)ᵀ * X - X * (Jᵀ)ᵀ‖ ≤ e := by
    rw [Matrix.transpose_transpose, norm_sub_rev (J * X)]
    exact hJJ
  have h := MatrixReadBits.shiftedSign_intertwine
    (contraction_projection hD) (contraction_projection hD) hJ.transpose hJ.transpose
    hDX htX hJX i
  rw [norm_sub_rev] at h
  simpa only [MatrixReadBits.shiftedSign, Matrix.transpose_transpose, decoded] using h

private theorem norm_le_card_mul {κ : Type*} [Fintype κ] {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (f : κ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ b)
    (h : a ^ 2 ≤ ∑ i, f i ^ 2) : a ≤ ((Fintype.card κ : ℝ) + 1) * b := by
  let c : ℝ := Fintype.card κ
  have hc : 0 ≤ c := by unfold c; positivity
  have hsum : (∑ i, f i ^ 2) ≤ c * b ^ 2 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, c] using
      (Finset.sum_le_sum fun i _ => (sq_le_sq₀ (hf i).1 hb).2 (hf i).2 :
        (∑ i, f i ^ 2) ≤ ∑ _i : κ, b ^ 2)
  have hc' : c ≤ (c + 1) ^ 2 := by nlinarith
  apply (sq_le_sq₀ ha (mul_nonneg (by positivity) hb)).1
  calc
    _ ≤ c * b ^ 2 := h.trans hsum
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc' (sq_nonneg _)

/-- The rounding cost for one decoded projection, in units of the row error. -/
def roundingFactor (m L : ℕ) : ℝ := 2 * ((m : ℝ) + 2) * (2 * L + 1)

/-- The aggregate constant depends polynomially on the printed row sizes,
the number of bits and slots, and the inverse seed gap. -/
def forbiddenFactor (s : MatrixSeed.ListOfRows m) (C : ℝ) : ℝ :=
  2 * ((s.L : ℝ) ^ 2 * (C ^ 2 *
    ((∑ r : Fin s.rows.length,
      (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2) +
      (m : ℝ) * (1 + roundingFactor m s.L) ^ 2)) +
    (1 + s.L + (s.L : ℝ) ^ 2 * ((m : ℝ) + 1)) ^ 2)

private theorem transpose_scalar_mul {A P : Mat N} (hA : Aᵀ = A) (hP : Pᵀ = P)
    {c : ℝ} (h : A * P = c • P) : P * A = c • P := by
  simpa only [Matrix.transpose_mul, hP, hA, Matrix.transpose_smul] using
    congrArg Matrix.transpose h

set_option maxHeartbeats 900000 in
/-- The forbidden-word bound on the compressed level, in unnormalized
coordinates. The bits and the claim are the rounded commuting projections.
The cover may still use the original claim. -/
theorem forbidden_trace_le (s : MatrixSeed.ListOfRows m) (C : ℝ)
    (bad : Finset (Fin m → Bool)) (gap : ∀ u ∈ bad, s.Gap u C)
    (P : Partition (Fin m → Bool) (Fin N)) (hunit : P.unit = 1)
    (X : Fin m → Mat N) (E E₀ D J : Mat N)
    (hX : ∀ k, Capacity.Edge.IsProjection (X k)) (hE : Capacity.Edge.IsProjection E)
    (hD : Capacity.Edge.IsProjection D) (hJ : Jᵀ * J = 1)
    (hEP : ∀ u, E * P.proj u = P.proj u * E) (hXE : ∀ k, X k * E = E * X k)
    (hbits : ∀ k u, X k * P.proj u = bitScalar (u k) • P.proj u)
    {e : ℝ} (he : 0 ≤ e)
    (hcover : ‖1 - ∑ i : Fin s.L, J ^ i.val * E₀ * Jᵀ ^ i.val‖ ≤ e)
    (hEchange : ‖E₀ - E‖ ≤ e)
    (hDcomm : ∀ k, ‖X k * D - D * X k‖ ≤ e)
    (hJcomm : ∀ k, ‖X k * J - J * X k‖ ≤ e)
    (hEcomm : ∀ i : Fin s.L, ‖E * decoded D J i.val - decoded D J i.val * E‖ ≤ e)
    (hrows : ∀ r : Fin s.rows.length, ‖MatrixPrintWords.eval
      (fun i => decoded D J i.val) s.rows[r] * E‖ ≤ e)
    (hpins : ∀ k, ‖(decoded D J (bitPin s k).val - X k) * E‖ ≤ e) :
    (P.select bad).trace ≤ forbiddenFactor s C * e ^ 2 := by
  classical
  let Z (i : Fin s.L) := decoded D J i.val
  let Q := refineClaim P E hE hEP
  have hQ : Q.unit = 1 := (refineClaim_unit _ _ _ _).trans hunit
  have hJc := orthogonal_contraction hJ
  have hZ (i : Fin s.L) := decoded_projection hD hJ i.val
  let B : Option (Fin m) → Mat N := fun k => k.elim E X
  let b : Option (Fin m) → Bool × (Fin m → Bool) → Bool :=
    fun k u => k.elim u.1 u.2
  have hB (k : Option (Fin m)) : Capacity.Edge.IsProjection (B k) := by
    cases k with
    | none => exact hE
    | some k => exact hX k
  have hb (k : Option (Fin m)) (u : Bool × (Fin m → Bool)) :
      B k * Q.proj u = bitScalar (b k u) • Q.proj u := by
    cases k with
    | none => exact refineClaim_flag _ _ _ _ u
    | some k => exact refineClaim_bit _ _ _ _ _ (hXE k).symm (fun u => u k) (hbits k) u
  have hsep (u v : Bool × (Fin m → Bool)) (h : u ≠ v) : ∃ k, b k u ≠ b k v := by
    by_contra! hno
    exact h (Prod.ext (hno none) (funext fun k => hno (some k)))
  have hcut (i : Fin s.L) : ‖Z i - pinch Q Q (Z i)‖ ≤
      ((m : ℝ) + 2) * ((2 * (s.L : ℝ) + 1) * e) := by
    have hsq := offdiag_sq_le_intertwine Q Q (Z i) (by rw [hQ, one_mul])
      (by rw [hQ, mul_one]) B B b
      (fun k u => transpose_scalar_mul (hB k).1 (Q.proj_transpose u) (hb k u)) hb hsep
    have hm (k : Option (Fin m)) : ‖B k * Z i - Z i * B k‖ ≤ (2 * (s.L : ℝ) + 1) * e := by
      have hh : (i.val : ℝ) ≤ s.L := by exact_mod_cast i.isLt.le
      cases k with
      | none =>
        exact (hEcomm i).trans (by nlinarith)
      | some k =>
        exact (decoded_commutator (hX k) hD hJc (hDcomm k) (hJcomm k) i.val).trans
          (mul_le_mul_of_nonneg_right (by linarith) he)
    have h := norm_le_card_mul (norm_nonneg _) (by positivity)
      (fun k => ‖B k * Z i - Z i * B k‖) (fun k => ⟨norm_nonneg _, hm k⟩) hsq
    simpa only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 1 = 2 by norm_num] using h
  choose A hA hAQ hZA using fun i => exists_block_rounding Q hQ (Z i) (hZ i)
  have hZA' (i : Fin s.L) : ‖Z i - A i‖ ≤ roundingFactor m s.L * e := by
    calc
      _ ≤ 2 * ‖Z i - pinch Q Q (Z i)‖ := hZA i
      _ ≤ 2 * (((m : ℝ) + 2) * ((2 * (s.L : ℝ) + 1) * e)) :=
        mul_le_mul_of_nonneg_left (hcut i) (by norm_num)
      _ = _ := by unfold roundingFactor; ring
  have hAr (u : Fin m → Bool) (i : Fin s.L) :
      (E * P.proj u) * A i = A i * (E * P.proj u) := hAQ i (true, u)
  have hclaim := claim_trace_le s P hunit E hE hEP X hbits A hA hAr hXE bad C gap
  have hr (r : Fin s.rows.length) : ‖polynomialEval 1 A (seedRows s r) * E‖ ≤
      (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) * e := by
    have hh := row_error_le E hE Z A hZ hA hZA' (seedRows s r)
    have hh' : ‖MatrixPrintWords.eval Z s.rows[r] * E‖ ≤ e := hrows r
    simp only [seedRows, eval_asPolynomial] at hh ⊢
    linarith
  have hp (k : Fin m) : ‖(A (bitPin s k) - X k) * E‖ ≤ (1 + roundingFactor m s.L) * e := by
    have hh := pin_error_le E (X k) (Z (bitPin s k)) (A (bitPin s k)) hE
    linarith [hpins k, hZA' (bitPin s k)]
  let K := (∑ r : Fin s.rows.length,
      (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2) +
      (m : ℝ) * (1 + roundingFactor m s.L) ^ 2
  have hr2 :
      (∑ r : Fin s.rows.length, ‖polynomialEval 1 A (seedRows s r) * E‖ ^ 2) ≤
      (∑ r : Fin s.rows.length,
        (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2) * e ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hr r))).2 (hr r)
  have hp2 : (∑ k, ‖(A (bitPin s k) - X k) * E‖ ^ 2) ≤
      ((m : ℝ) * (1 + roundingFactor m s.L) ^ 2) * e ^ 2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hp k))).2 (hp k)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow, mul_assoc] using hh
  have he2 : (P.select bad * E).trace ≤ (C ^ 2 * K) * e ^ 2 := by
    apply hclaim.trans
    have hh := mul_le_mul_of_nonneg_left (add_le_add hr2 hp2) (sq_nonneg C)
    simpa only [K, add_mul, mul_add, mul_assoc] using hh
  have hJL : P.unit * J = J := by rw [hunit, one_mul]
  have hJR : J * P.unit = J := by rw [hunit, mul_one]
  have hjcut := offdiag_sq_le_intertwine P P J hJL hJR X X (fun k u => u k)
    (fun k u => transpose_scalar_mul (hX k).1 (P.proj_transpose u) (hbits k u))
    hbits (by
      intro u v huv
      by_contra! hn
      exact huv (funext hn))
  have hjnorm : ‖J - pinch P P J‖ ≤ ((m : ℝ) + 1) * e := by
    simpa only [Fintype.card_fin] using norm_le_card_mul (norm_nonneg _) he
      (fun k => ‖X k * J - J * X k‖) (fun k => ⟨norm_nonneg _, hJcomm k⟩) hjcut
  have hgcomm :
      ‖J * P.select bad - P.select bad * J‖ ≤ ((m : ℝ) + 1) * e := by
    rw [norm_sub_rev]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (selectIntertwine_sq_le P P J hJL hJR bad)).trans hjnorm
  have hG := P.select_isProjection bad
  have hGE := projection_mul_of_commute hG hE (select_commute P bad E hEP)
  have h := cover_trace_le s.L hG hE hGE hJc (a := e) (b := ((m : ℝ) + 1) * e)
    (c := e) (by positivity) hcover hgcomm hEchange
  refine h.trans ?_
  have hn := mul_le_mul_of_nonneg_left he2 (sq_nonneg (s.L : ℝ))
  have hh := mul_le_mul_of_nonneg_left (add_le_add hn
    (le_refl ((e + s.L * e + (s.L : ℝ) ^ 2 * (((m : ℝ) + 1) * e)) ^ 2)))
    (by norm_num : (0 : ℝ) ≤ 2)
  apply hh.trans_eq
  unfold forbiddenFactor K
  ring

/-- The sum of the forbidden word masses, using the original ambient
dimension as divisor even when all matrices have been restricted to the level. -/
theorem forbidden_mass_le (s : MatrixSeed.ListOfRows m) (C : ℝ)
    (bad : Finset (Fin m → Bool)) (gap : ∀ u ∈ bad, s.Gap u C)
    (X : Fin m → Mat N) (E E₀ D J : Mat N)
    (hX : ∀ k, Capacity.Edge.IsProjection (X k)) (hE : Capacity.Edge.IsProjection E)
    (hD : Capacity.Edge.IsProjection D) (hJ : Jᵀ * J = 1)
    (hXX : ∀ j k, X j * X k = X k * X j) (hXE : ∀ k, X k * E = E * X k)
    {e : ℝ} (he : 0 ≤ e)
    (hcover : ‖1 - ∑ i : Fin s.L, J ^ i.val * E₀ * Jᵀ ^ i.val‖ ≤ e)
    (hEchange : ‖E₀ - E‖ ≤ e)
    (hDcomm : ∀ k, ‖X k * D - D * X k‖ ≤ e)
    (hJcomm : ∀ k, ‖X k * J - J * X k‖ ≤ e)
    (hEcomm : ∀ i : Fin s.L, ‖E * decoded D J i.val - decoded D J i.val * E‖ ≤ e)
    (hrows : ∀ r : Fin s.rows.length, ‖MatrixPrintWords.eval
      (fun i => decoded D J i.val) s.rows[r] * E‖ ≤ e)
    (hpins : ∀ k, ‖(decoded D J (bitPin s k).val - X k) * E‖ ≤ e)
    (ambient : ℕ) (hambient : 0 < ambient) :
    (∑ u ∈ bad, ((joint X hX hXX).proj u).trace / (ambient : ℝ)) ≤
      forbiddenFactor s C * (e / Real.sqrt ambient) ^ 2 := by
  let P := joint X hX hXX
  have hEP : ∀ u, E * P.proj u = P.proj u * E :=
    fun u => (joint_proj_commute X hX hXX (fun k => (hXE k).symm) u).eq
  have ht := forbidden_trace_le s C bad gap P (joint_unit X hX hXX)
    X E E₀ D J hX hE hD hJ hEP hXE (fun k u => mul_joint_proj X hX hXX u k)
    he hcover hEchange hDcomm hJcomm hEcomm hrows hpins
  change (∑ u ∈ bad, (P.proj u).trace / (ambient : ℝ)) ≤ _
  rw [← Finset.sum_div, ← Matrix.trace_sum]
  change (P.select bad).trace / (ambient : ℝ) ≤ _
  have hpos : (0 : ℝ) < ambient := by exact_mod_cast hambient
  rw [div_pow, Real.sq_sqrt hpos.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht hpos.le

private theorem perturb_commutator {X Y T : Mat N} (hT : Contraction T) :
    ‖X * T - T * X‖ ≤ ‖Y * T - T * Y‖ + 2 * ‖X - Y‖ := by
  have h : X * T - T * X =
      (Y * T - T * Y) + ((X - Y) * T - T * (X - Y)) := by noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hh := (norm_sub_le ((X - Y) * T) (T * (X - Y))).trans
    (add_le_add (mul_right_le hT _) (mul_left_le hT _))
  linarith

private theorem nat_le_sum_of_mem {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with hh | hh
    · omega
    · have h' := ih hh
      omega

private theorem row_length_le_size (s : MatrixSeed.ListOfRows m) (r : Fin s.rows.length) :
    s.rows[r].length + MatrixPrintWords.letters s.rows[r] ≤ s.size := by
  have hmem : s.rows[r].length + MatrixPrintWords.letters s.rows[r] ∈
      s.rows.map (fun row => row.length + MatrixPrintWords.letters row) :=
    List.mem_map.mpr ⟨s.rows[r], List.getElem_mem r.isLt, rfl⟩
  have h := nat_le_sum_of_mem hmem
  unfold MatrixSeed.ListOfRows.size
  omega

/-- A polynomial in the printed size bounds the finer row-dependent constant. -/
theorem forbiddenFactor_le_size (s : MatrixSeed.ListOfRows m) (C : ℝ) :
    forbiddenFactor s C ≤
      2 * ((s.size : ℝ) ^ 2 * (C ^ 2 *
        (((s.size : ℝ) + m) * (1 + roundingFactor m s.size * s.size) ^ 2)) +
        (1 + (s.size : ℝ) + (s.size : ℝ) ^ 2 * ((m : ℝ) + 1)) ^ 2) := by
  have hL : s.L ≤ s.size := by unfold MatrixSeed.ListOfRows.size; omega
  have hSN : 1 ≤ s.size := by have hp := s.pos; omega
  have hS : (1 : ℝ) ≤ s.size := by exact_mod_cast hSN
  have hcount : (s.rows.length : ℝ) ≤ s.size := by
    exact_mod_cast (show s.rows.length ≤ s.size by unfold MatrixSeed.ListOfRows.size; omega)
  have hL' : (s.L : ℝ) ≤ s.size := by exact_mod_cast hL
  have hround : roundingFactor m s.L ≤ roundingFactor m s.size := by
    unfold roundingFactor
    gcongr
  have hround0 : 0 ≤ roundingFactor m s.L := by unfold roundingFactor; positivity
  have hround1 : 0 ≤ roundingFactor m s.size := by unfold roundingFactor; positivity
  let K := (1 + roundingFactor m s.size * (s.size : ℝ)) ^ 2
  have hs (r : Fin s.rows.length) : polynomialSize (seedRows s r) ≤ (s.size : ℝ) := by
    rw [seedRows, size_asPolynomial]
    exact_mod_cast (show MatrixPrintWords.letters s.rows[r] ≤ s.size by
      have hh := row_length_le_size s r; omega)
  have hs0 (r : Fin s.rows.length) : 0 ≤ polynomialSize (seedRows s r) := by
    rw [seedRows, size_asPolynomial]
    positivity
  have hl (r : Fin s.rows.length) :
      (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2 ≤ K := by
    have hsr := hs r
    have hs0r := hs0 r
    unfold K
    gcongr
  have hp : (1 + roundingFactor m s.L) ^ 2 ≤ K := by
    unfold K
    have hh := mul_le_mul hround hS zero_le_one hround1
    rw [mul_one] at hh
    gcongr
  have hh :
      (∑ r : Fin s.rows.length,
        (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2) ≤
          (s.size : ℝ) * K := by
    calc
      _ ≤ ∑ _r : Fin s.rows.length, K := Finset.sum_le_sum fun r _ => hl r
      _ = (s.rows.length : ℝ) * K := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
  have hterm :
      (∑ r : Fin s.rows.length,
        (1 + roundingFactor m s.L * polynomialSize (seedRows s r)) ^ 2) +
        (m : ℝ) * (1 + roundingFactor m s.L) ^ 2 ≤ ((s.size : ℝ) + m) * K := by
    rw [add_mul]
    exact add_le_add hh (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  unfold forbiddenFactor
  gcongr

/-- Cost of transferring the printed residuals to the rounded letters. -/
def printedFactor (s : MatrixSeed.ListOfRows m) : ℝ :=
  ((s.size : ℝ) + 4) * MatrixRepair.repairFactor m

set_option maxHeartbeats 600000 in
/-- The aggregate forbidden-word mass bound starting with the raw printed
matrix tests. The rounded witness may be shared with the digit estimates. -/
theorem forbidden_mass_le_of_tests (s : MatrixSeed.ListOfRows m) (C : ℝ)
    (bad : Finset (Fin m → Bool)) (gap : ∀ u ∈ bad, s.Gap u C)
    {X : Fin m → Mat N} {E D J : Mat N} {e : ℝ}
    (tests : MatrixPrinted.Tests s X E D J e) (r : MatrixRepair.Rounded X E e)
    (ambient : ℕ) (hambient : 0 < ambient) :
    (∑ u ∈ bad, (r.partition.proj u).trace / (ambient : ℝ)) ≤
      (forbiddenFactor s C * printedFactor s ^ 2) * (e / Real.sqrt ambient) ^ 2 := by
  let Z (i : Fin s.L) := decoded D J i.val
  have hZ (i : Fin s.L) : Contraction (Z i) :=
    contraction_projection (decoded_projection tests.data tests.shift i.val)
  have he := tests.nonneg
  let x := MatrixRepair.repairFactor m * e
  have hex : e ≤ x := by
    have hh : (1 : ℝ) ≤ MatrixRepair.repairFactor m := by
      unfold MatrixRepair.repairFactor
      nlinarith [sq_nonneg ((m : ℝ) + 1)]
    simpa only [x, one_mul] using mul_le_mul_of_nonneg_right hh he
  have hx0 : 0 ≤ x := he.trans hex
  let a := ((s.size : ℝ) + 4) * x
  have h₃ : 3 * x ≤ a := by
    apply mul_le_mul_of_nonneg_right _ hx0
    have hs : (0 : ℝ) ≤ s.size := Nat.cast_nonneg _
    linarith
  have h₄ : 4 * x ≤ a :=
    mul_le_mul_of_nonneg_right (by have hs : (0 : ℝ) ≤ s.size := Nat.cast_nonneg _; linarith) hx0
  have h₁ : x ≤ a := by linarith
  have ha : 0 ≤ a := hx0.trans h₁
  have hd (k : Fin m) : ‖r.bits k * D - D * r.bits k‖ ≤ a := by
    have h := perturb_commutator (X := r.bits k) (Y := X k) (contraction_projection tests.data)
    rw [norm_sub_rev (r.bits k)] at h
    linarith [tests.commD k, r.bit_close k]
  have hj (k : Fin m) : ‖r.bits k * J - J * r.bits k‖ ≤ a := by
    have h := perturb_commutator (X := r.bits k) (Y := X k) (orthogonal_contraction tests.shift)
    rw [norm_sub_rev (r.bits k)] at h
    linarith [tests.commJ k, r.bit_close k]
  have hE (i : Fin s.L) : ‖r.claim * Z i - Z i * r.claim‖ ≤ a := by
    have h := perturb_commutator (X := r.claim) (Y := E) (hZ i)
    rw [norm_sub_rev r.claim] at h
    have h' : ‖E * Z i - Z i * E‖ ≤ e := tests.decodeE i
    linarith [r.claim_close]
  have hr (j : Fin s.rows.length) : ‖MatrixPrintWords.eval Z s.rows[j] * r.claim‖ ≤ a := by
    let V := MatrixPrintWords.eval Z s.rows[j]
    have hlen : (s.rows[j].length : ℝ) ≤ s.size := by
      exact_mod_cast (show s.rows[j].length ≤ s.size by have h := row_length_le_size s j; omega)
    have hdist : ‖r.claim - E‖ ≤ x := by rw [norm_sub_rev]; exact r.claim_close
    have hnorm := (frobenius_mul_left V (r.claim - E)).trans
      (mul_le_mul (MatrixPrintWords.opNorm_eval_le hZ s.rows[j]) hdist
        (norm_nonneg _) (Nat.cast_nonneg _))
    have hraw : ‖V * E‖ ≤ e := tests.rows j
    have hsplit : V * r.claim = V * E + V * (r.claim - E) := by rw [Matrix.mul_sub]; abel
    change ‖V * r.claim‖ ≤ a
    rw [hsplit]
    have hab := mul_le_mul_of_nonneg_right hlen hx0
    have h := (norm_add_le _ _).trans (add_le_add hraw hnorm)
    dsimp only [a]
    linarith
  have hp (k : Fin m) : ‖(Z (bitPin s k) - r.bits k) * r.claim‖ ≤ a := by
    let V := Z (bitPin s k) - X k
    have hsplit : (Z (bitPin s k) - r.bits k) * r.claim =
        V * E + (V * (r.claim - E) + (X k - r.bits k) * r.claim) := by
      simp only [V, Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hV : opNorm V ≤ 2 := (opNorm_sub _ _).trans (by
      have hz : opNorm (Z (bitPin s k)) ≤ 1 := hZ _
      have hb : opNorm (X k) ≤ 1 := tests.contract k
      linarith)
    have hdist : ‖r.claim - E‖ ≤ x := by rw [norm_sub_rev]; exact r.claim_close
    have hnorm := (frobenius_mul_left V (r.claim - E)).trans
      (mul_le_mul hV hdist (norm_nonneg _) (by norm_num))
    have hraw : ‖V * E‖ ≤ e := tests.pins k
    have hb := (mul_right_le (contraction_projection r.claim_projection) (X k - r.bits k)).trans
      (r.bit_close k)
    rw [hsplit]
    have h := (norm_add_le _ _).trans (add_le_add hraw
      ((norm_add_le _ _).trans (add_le_add hnorm hb)))
    linarith
  have h := forbidden_mass_le s C bad gap r.bits r.claim E D J
    r.bit_projection r.claim_projection tests.data tests.shift
    (fun j k => (r.bit_commute j k).eq) (fun k => (r.claim_commute k).eq.symm) ha
    (tests.cover.trans (hex.trans h₁)) (r.claim_close.trans h₁) hd hj hE hr hp ambient hambient
  apply h.trans_eq
  have hscale : a = printedFactor s * e := by
    unfold a x printedFactor
    ring
  rw [hscale, mul_div_assoc, mul_pow]
  ring

end Networks.MatrixForbidden

#print axioms Networks.MatrixForbidden.forbidden_trace_le
#print axioms Networks.MatrixForbidden.forbidden_mass_le
#print axioms Networks.MatrixForbidden.forbidden_mass_le_of_tests
#print axioms Networks.MatrixForbidden.forbiddenFactor_le_size
