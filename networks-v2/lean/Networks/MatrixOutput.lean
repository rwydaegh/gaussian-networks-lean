import Networks.MatrixSweep
import Networks.MatrixMachineCycle

/-! Output registers in the finite cyclic clock. The estimates use the
initial marker, without ever treating consecutive translated states as
disjoint subspaces. -/

noncomputable section
namespace Networks.MatrixOutput

open Networks.MatrixClock Networks.MatrixMachine.Cycle Networks.MatrixSweep
open scoped Matrix
variable {N T : ℕ} {e d : ℝ}

section Operator
open scoped Matrix.Norms.L2Operator

private theorem lin_op {A B C : Mat N} {b c : ℝ}
    (hA : Contraction A) (hB : Contraction B) (hC : Contraction C)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    opNorm (A - b • B - c • C) ≤ 3 := by
  have hb' : opNorm (b • B) ≤ 1 := (norm_smul_le _ _).trans (by
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hB)
  have hc' : opNorm (c • C) ≤ 1 := (norm_smul_le _ _).trans (by
    rw [Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hC)
  have ha : opNorm A ≤ 1 := hA
  exact (opNorm_sub _ _).trans (by linarith [opNorm_sub A (b • B)])
end Operator

open scoped Matrix.Norms.Frobenius

theorem shift_error {U X : Mat N} (hU : Contraction U) (hi : Uᵀ * U = 1)
    (hcomm : ‖X * U - U * X‖ ≤ e) (t : ℕ) :
    ‖shift U X t - X‖ ≤ t * e := by
  induction t with
  | zero => simp [shift]
  | succ t ih =>
    have he : shift U X (t+1) - X =
        Uᵀ * (shift U X t - X) * U + Uᵀ * (X * U - U * X) := by
      rw [shift, mul_sub, sub_mul, mul_sub, ← Matrix.mul_assoc Uᵀ U, hi, one_mul,
        ← Matrix.mul_assoc]
      abel
    rw [he, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((mul_right_le hU _).trans ((mul_left_le hU.transpose _).trans ih))
      ((mul_left_le hU.transpose _).trans hcomm))

/-- The intended update is z' = bI + Xz, y' = c y + r z.
For a word reset choose b=1 and X=0. For a signed term choose
c=1, r=±1/T. A sum reset has c=r=0. -/
structure Run (N T : ℕ) (e d : ℝ) where
  U : Mat N
  K : Mat N
  H : Mat N
  X : ℕ → Mat N
  S : ℕ → Mat N
  ξ : ℕ → Mat N
  Z : ℕ → Mat N
  Y : ℕ → Mat N
  z : ℕ → Mat N
  y : ℕ → Mat N
  b : ℕ → ℝ
  c : ℕ → ℝ
  r : ℕ → ℝ
  length_pos : 0 < T
  defect_nonneg : 0 ≤ e
  discard_nonneg : 0 ≤ d
  unitary : Uᵀ * U = 1
  contract : Contraction U
  counter : Contraction K
  marker : Contraction H
  clock : ‖Uᵀ * K * U - K - (T : ℝ)⁻¹ • (1 : Mat N) + H‖ ≤ e
  letter : ∀ t < T - 1, Contraction (X t)
  comm : ∀ t < T - 1, ‖X t * U - U * X t‖ ≤ e
  cb : ∀ t < T - 1, |b t| ≤ 1
  cc : ∀ t < T - 1, |c t| ≤ 1
  cr : ∀ t < T - 1, |r t| ≤ (T : ℝ)⁻¹
  zc : ∀ t ≤ T, Contraction (Z t)
  yc : ∀ t ≤ T, Contraction (Y t)
  history : ∀ t < T - 1, Contraction (ξ t)
  discard : ∀ t < T - 1, ‖S t * ξ t - H‖ ≤ d
  resetZ : ‖(Z 0 - z 0) * H‖ ≤ e
  resetY : ‖(Y 0 - y 0) * H‖ ≤ e
  word : ∀ t < T - 1, z (t+1) = b t • (1 : Mat N) + X t * z t
  accum : ∀ t < T - 1, y (t+1) = c t • y t + r t • z t
  writeZ : ∀ t < T - 1, ‖(Z (t+1) - b t • (1 : Mat N) -
    shift U (X t) (t+1) * Z t) * S t‖ ≤ e
  writeY : ∀ t < T - 1, ‖(Y (t+1) - c t • Y t - r t • Z t) * S t‖ ≤ e

namespace Run

variable (s : Run N T e d)

def dz (t : ℕ) := ‖(s.Z t - s.z t) * s.H‖
def dy (t : ℕ) := ‖(s.Y t - s.y t) * s.H‖

theorem word_step (t : ℕ) (ht : t < T - 1) :
    s.dz (t+1) ≤ s.dz t + (e + 3*d + T*e) := by
  let L := shift s.U (s.X t) (t+1)
  let F := s.Z (t+1) - s.b t • (1 : Mat N) - L * s.Z t
  have hL : Contraction L := shift_contract s.contract (s.letter t ht) (t+1)
  have hf : opNorm F ≤ 3 := by
    simpa only [one_smul] using lin_op (s.zc (t+1) (by omega)) contraction_one
      (hL.mul (s.zc t (by omega))) (s.cb t ht) (le_of_eq (abs_one : |(1 : ℝ)| = 1))
  have hwrite := replace_history (s.history t ht) (s.writeZ t ht) hf (s.discard t ht)
    (by norm_num)
  have hmove : ‖(L - s.X t) * (s.Z t * s.H)‖ ≤ T * e :=
    (mul_right_le ((s.zc t (by omega)).mul s.marker) _).trans
      ((shift_error s.contract s.unitary (s.comm t ht) (t+1)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t+1 ≤ T by omega)) s.defect_nonneg))
  have he : (s.Z (t+1) - s.z (t+1)) * s.H = F * s.H +
      (L - s.X t) * (s.Z t * s.H) + s.X t * ((s.Z t - s.z t) * s.H) := by
    rw [s.word t ht]
    simp only [F, sub_mul, add_mul, Matrix.mul_assoc, mul_sub]
    abel
  unfold dz
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hwrite hmove) (mul_left_le (s.letter t ht) _)).trans ?_))
  linarith

theorem sum_step (t : ℕ) (ht : t < T - 1) :
    s.dy (t+1) ≤ s.dy t + (e + 3*d + T*e) + s.dz t / T := by
  let F := s.Y (t+1) - s.c t • s.Y t - s.r t • s.Z t
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast s.length_pos
  have hf : opNorm F ≤ 3 := lin_op (s.yc (t+1) (by omega)) (s.yc t (by omega))
    (s.zc t (by omega)) (s.cc t ht) ((s.cr t ht).trans (inv_le_one_of_one_le₀ ht1))
  have hwrite := replace_history (s.history t ht) (s.writeY t ht) hf (s.discard t ht)
    (by norm_num)
  have he : (s.Y (t+1) - s.y (t+1)) * s.H = F * s.H +
      s.c t • ((s.Y t - s.y t) * s.H) + s.r t • ((s.Z t - s.z t) * s.H) := by
    rw [s.accum t ht]
    simp only [F, sub_mul, add_mul, smul_mul_assoc, smul_sub]
    abel
  have h₁ : ‖s.c t • ((s.Y t - s.y t) * s.H)‖ ≤ s.dy t := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (s.cc t ht)
  have h₂ : ‖s.r t • ((s.Z t - s.z t) * s.H)‖ ≤ s.dz t / T := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (s.cr t ht) (norm_nonneg _)
  rw [dy, he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hwrite h₁) h₂).trans ?_))
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) s.defect_nonneg]

theorem output (t : ℕ) (ht : t < T - 1) :
    s.dy t ≤ (2*t + 1) * (e + 3*d + T*e) := by
  have he := s.defect_nonneg
  have hd := s.discard_nonneg
  have h : e ≤ e + 3*d + T*e := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) he]
  have hl : 0 < T - 1 := by omega
  have step (i : ℕ) (hi : i < T - 1) :
      s.dy (i+1) ≤ s.dy i + (e + 3*d + T*e) + s.dz i / ((T-1 : ℕ) : ℝ) := by
    refine (s.sum_step i hi).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hl)
      (by exact_mod_cast (Nat.sub_le T 1))
  exact (output_error (z := s.dz) (y := s.dy) hl (he.trans h)
    (s.resetZ.trans h) (s.resetY.trans h) s.word_step step t ht.le).2

theorem marker_error {t : ℕ} (ht : t < T - 1) (htest : ‖s.Y t * s.S t‖ ≤ e)
    (f : Mat N) (hf : f = (T : ℝ) • s.y t) :
    ‖f * s.H‖ ≤ 4 * (T : ℝ)^2 * (e + 3*d + T*e) := by
  have h₁ : ‖s.Y t * s.H‖ ≤ e + 1*d := replace_history (s.history t ht) htest
    (s.yc t (by omega)) (s.discard t ht) zero_le_one
  have ht1 : (1 : ℝ) ≤ T := by exact_mod_cast s.length_pos
  have he := s.defect_nonneg
  have hd := s.discard_nonneg
  let u := e + 3*d + T*e
  have hu : 0 ≤ u := by unfold u; positivity
  have hle : 2 * (t : ℝ) + 1 ≤ 3 * T := by
    linarith [show (t : ℝ) ≤ T by exact_mod_cast (show t ≤ T by omega)]
  have h₂ : ‖(s.Y t - s.y t) * s.H‖ ≤ 3*T*u :=
    (s.output t ht).trans (mul_le_mul_of_nonneg_right hle hu)
  have h₃ : e + 1*d ≤ (T : ℝ) * u := by
    refine le_trans (b := u) ?_ (le_mul_of_one_le_left hu ht1)
    unfold u
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) he]
  have h₄ : ‖s.y t * s.H‖ ≤ 4*T*u := by
    rw [show s.y t * s.H = s.Y t * s.H - (s.Y t - s.y t) * s.H by
      rw [sub_mul, sub_sub_cancel]]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hf, smul_mul_assoc, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg T)).trans ?_
  unfold u
  exact le_of_eq (by ring)

/-- If the retained history costs at most C T⁴ e, every tested row incurs
at most (26+24C) T⁷ e in the whole level. The estimates on f count terms
and factors, respectively. -/
theorem whole_error {t : ℕ} (ht : t < T - 1) (htest : ‖s.Y t * s.S t‖ ≤ e)
    (f : Mat N) (hf : f = (T : ℝ) • s.y t)
    (hop : opNorm f ≤ T) (hcomm : ‖f * s.Uᵀ - s.Uᵀ * f‖ ≤ T * e)
    {C : ℝ} (hd : d ≤ C * (T : ℝ)^4 * e) :
    ‖f‖ ≤ (26 + 24*C) * (T : ℝ)^7 * e := by
  have he := s.defect_nonneg
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast s.length_pos
  have h₀ : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have h₁ : (T : ℝ) * e ≤ (T : ℝ)^4 * e :=
    mul_le_mul_of_nonneg_right (by simpa using
      (pow_le_pow_right₀ hT (by decide : 1 ≤ 4))) he
  have h₂ : e ≤ (T : ℝ)^4 * e := le_mul_of_one_le_left he (one_le_pow₀ hT)
  have h₃ : (T : ℝ) * e ≤ (T : ℝ)^6 * e :=
    mul_le_mul_of_nonneg_right (by simpa using
      (pow_le_pow_right₀ hT (by decide : 1 ≤ 6))) he
  have h₄ : (T : ℝ)^2 * e ≤ (T : ℝ)^6 * e :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by decide : 2 ≤ 6)) he
  have hmarker : ‖f * s.H‖ ≤ (8 + 12*C) * (T : ℝ)^6 * e := by
    refine (s.marker_error ht htest f hf).trans ?_
    have eq : (8 + 12*C) * (T : ℝ)^6 * e =
        4 * (T : ℝ)^2 * ((2 + 3*C) * (T : ℝ)^4 * e) := by ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcomm' : 4 * (T : ℝ) * ‖f * s.Uᵀ - s.Uᵀ * f‖ ≤ 4 * (T : ℝ)^6 * e := by
    refine (mul_le_mul_of_nonneg_left hcomm (by positivity : 0 ≤ 4*(T : ℝ))).trans ?_
    linarith
  refine (whole_level (f := f) s.length_pos s.contract s.unitary s.counter s.marker s.clock).trans ?_
  have eq : (26 + 24*C) * (T : ℝ)^7 * e =
      2 * T * ((13 + 12*C) * (T : ℝ)^6 * e) := by ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hop he]) (by positivity)

/-- The base 256 is independent of the digit width, number of coordinates,
runtime multiplier, and language. -/
theorem printed_error {t : ℕ} (ht : t < T - 1) (htest : ‖s.Y t * s.S t‖ ≤ e)
    (f : Mat N) (hf : f = (T : ℝ) • s.y t)
    (hop : opNorm f ≤ T) (hcomm : ‖f * s.Uᵀ - s.Uᵀ * f‖ ≤ T * e)
    {C L A δ : ℝ} (hC : 0 ≤ C) (hd : d ≤ C * (T : ℝ)^4 * e)
    (n : ℕ) (hT : (T : ℝ) = L * 2^n) (he : e ≤ A * 2^n * δ) :
    ‖f‖ ≤ ((26 + 24*C) * L^7 * A) * 256^n * δ := by
  refine (s.whole_error ht htest f hf hop hcomm hd).trans
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (26 + 24*C) * (T : ℝ)^7)).trans ?_)
  rw [hT, mul_pow, ← pow_mul, Nat.mul_comm n 7, pow_mul,
      show (256 : ℝ) = 2^7 * 2 by norm_num, mul_pow (2^7 : ℝ)]
  exact le_of_eq (by ring)

end Run
end Networks.MatrixOutput

#print axioms Networks.MatrixOutput.Run.marker_error
#print axioms Networks.MatrixOutput.Run.printed_error
