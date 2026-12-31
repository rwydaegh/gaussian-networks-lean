import Capacity.Model
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian word rates in nats per real coordinate. The trace bound below
is uniform over all word lengths, including temporally correlated inputs. -/
noncomputable section
namespace Capacity.Channel
open Matrix

variable {n : ℕ}

private theorem spectral_det {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) :
    (1 + A).det = ∏ i, (1 + h.1.eigenvalues i) := by
  let U := Unitary.conjStarAlgAut ℝ _ h.1.eigenvectorUnitary
  have he : 1 + A = U (1 + diagonal (RCLike.ofReal ∘ h.1.eigenvalues)) := by
    rw [map_add, map_one, ← h.1.spectral_theorem]
  rw [he]
  change (U (diagonal (fun _ => (1 : ℝ)) + _)).det = _
  rw [diagonal_add]
  simp [U, -Unitary.conjStarAlgAut_apply]

theorem det_noise_ge_one {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) :
    1 ≤ (1 + A).det := by
  rw [spectral_det h]
  exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (h.eigenvalues_nonneg i)

theorem log_det_noise_le_trace {A : Matrix (Fin n) (Fin n) ℝ} (h : A.PosSemidef) :
    Real.log (1 + A).det ≤ A.trace := by
  have hp (i) : 0 < 1 + h.1.eigenvalues i := add_pos_of_pos_of_nonneg one_pos
    (h.eigenvalues_nonneg i)
  rw [spectral_det h, Real.log_prod (fun i _ => (hp i).ne'), h.1.trace_eq_sum_eigenvalues]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using Real.log_le_sub_one_of_pos (hp i)

private theorem entry_bound {S : Matrix (Fin n) (Fin n) ℝ} (h : S.PosSemidef)
    (j l : Fin n) (a b : ℝ) :
    a * S j l * b ≤ (a ^ 2 + b ^ 2) * S.trace := by
  have eq : S l j = S j l := by simpa using congrFun (congrFun h.1.eq j) l
  have hx := h.dotProduct_mulVec_nonneg (Pi.single j a - Pi.single l b)
  simp [mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single, eq] at hx
  have diag (i : Fin n) : S i i ≤ S.trace :=
    Finset.single_le_sum (f := fun m => S m m) (fun _ _ => h.diag_nonneg) (Finset.mem_univ i)
  nlinarith [mul_le_mul_of_nonneg_left (diag j) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (diag l) (sq_nonneg b),
    mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) h.trace_nonneg]

private theorem split_sum {d k : ℕ} (f : Fin (d*k) → ℝ) :
    ∑ i, f i = ∑ i : Fin d, ∑ u : Fin k, f (finProdFinEquiv (i,u)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type]

variable (H : Channel) {k : ℕ}

def transfer (k : ℕ) (M : Matrix (Fin H.d) (Fin H.d) ℚ)
    (S : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) :=
  H.lift k M * S * (H.lift k M)ᵀ

theorem transfer_psd (M : Matrix (Fin H.d) (Fin H.d) ℚ)
    {S : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ} (h : S.PosSemidef) :
    (H.transfer k M S).PosSemidef := by
  simpa [transfer] using h.mul_mul_conjTranspose_same (H.lift k M)

private def gain (M : Matrix (Fin H.d) (Fin H.d) ℚ) : ℝ :=
  ∑ i, ∑ l, ∑ j, ((M i j : ℝ)^2 + (M i l : ℝ)^2)

private theorem trace_transfer (M : Matrix (Fin H.d) (Fin H.d) ℚ)
    {S : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ} (h : S.PosSemidef) :
    (H.transfer k M S).trace ≤ H.gain M * S.trace := by
  let e (u : Fin k) (i : Fin H.d) := finProdFinEquiv (i,u)
  let T (u) := S.submatrix (e u) (e u)
  have he : S.trace = ∑ u, (T u).trace := by
    rw [trace, split_sum, Finset.sum_comm]
    rfl
  rw [he, Finset.mul_sum, trace, split_sum, Finset.sum_comm]
  refine Finset.sum_le_sum fun u _ => ?_
  simp only [gain, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [diag_apply, transfer, Matrix.mul_apply, transpose_apply]
  rw [split_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only [lift_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [split_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [T, e, ite_mul] using entry_bound (h.submatrix (e u)) j l (M i j) (M i l)

/-- The determinant quotient for the two receivers. -/
def detRatio (k : ℕ) (S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) : ℝ :=
  let A := H.transfer k H.h11 S₁
  let B := H.transfer k H.h12 S₂
  let C := H.transfer k H.h21 S₁
  let D := H.transfer k H.h22 S₂
  ((1 + A + B).det * (1 + C + D).det) / ((1 + B).det * (1 + C).det)

/-- Both interference-plus-noise determinants are positive. -/
theorem interference_det_pos {S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    0 < (1 + H.transfer k H.h12 S₂).det ∧ 0 < (1 + H.transfer k H.h21 S₁).det :=
  ⟨one_pos.trans_le (det_noise_ge_one (H.transfer_psd _ h₂)),
   one_pos.trans_le (det_noise_ge_one (H.transfer_psd _ h₁))⟩

theorem detRatio_pos {S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) : 0 < H.detRatio k S₁ S₂ := by
  obtain ⟨hb,hc⟩ := H.interference_det_pos h₁ h₂
  simp only [detRatio, add_assoc]
  exact div_pos (mul_pos
    (one_pos.trans_le (det_noise_ge_one ((H.transfer_psd _ h₁).add (H.transfer_psd _ h₂))))
    (one_pos.trans_le (det_noise_ge_one ((H.transfer_psd _ h₁).add (H.transfer_psd _ h₂)))))
    (mul_pos hb hc)

theorem normalization_pos (hd : 0 < H.d) (hk : 0 < k) :
    0 < 2 * (H.d : ℝ) * k := by positivity

def gaussianRate (k : ℕ) (S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ) : ℝ :=
  Real.log (H.detRatio k S₁ S₂) / (2 * (H.d : ℝ) * k)

theorem gaussianRate_exp (hd : 0 < H.d) (hk : 0 < k)
    {S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    Real.exp (2 * (H.d : ℝ) * k * H.gaussianRate k S₁ S₂) = H.detRatio k S₁ S₂ := by
  rw [gaussianRate, mul_div_cancel₀ _ (H.normalization_pos hd hk).ne',
    Real.exp_log (H.detRatio_pos h₁ h₂)]

def gaussianRatesK (k : ℕ) : Set ℝ :=
  {r | ∃ S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ,
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      S₁.trace ≤ (H.d : ℝ) * k / 2 ∧ S₂.trace ≤ (H.d : ℝ) * k / 2 ∧
      r = H.gaussianRate k S₁ S₂}

def gaussianK (k : ℕ) : ℝ := sSup (H.gaussianRatesK k)

def gaussianRates : Set ℝ := {r | ∃ k : ℕ, 0 < k ∧ r ∈ H.gaussianRatesK k}

def gaussian : ℝ := sSup H.gaussianRates

private theorem log_ratio_le {S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    Real.log (H.detRatio k S₁ S₂) ≤
      (H.transfer k H.h11 S₁).trace + (H.transfer k H.h12 S₂).trace +
      ((H.transfer k H.h21 S₁).trace + (H.transfer k H.h22 S₂).trace) := by
  have ha := (H.transfer_psd H.h11 h₁).add (H.transfer_psd H.h12 h₂)
  have hd := (H.transfer_psd H.h21 h₁).add (H.transfer_psd H.h22 h₂)
  have hb := det_noise_ge_one (H.transfer_psd H.h12 h₂)
  have hc := det_noise_ge_one (H.transfer_psd H.h21 h₁)
  have hx := one_pos.trans_le (det_noise_ge_one ha)
  have hy := one_pos.trans_le (det_noise_ge_one hd)
  have hz := one_le_mul_of_one_le_of_one_le hb hc
  simp only [detRatio, add_assoc]
  rw [Real.log_div (mul_pos hx hy).ne' (one_pos.trans_le hz).ne',
    Real.log_mul hx.ne' hy.ne']
  refine (sub_le_self _ (Real.log_nonneg hz)).trans ?_
  simpa only [trace_add, add_assoc] using
    add_le_add (log_det_noise_le_trace ha) (log_det_noise_le_trace hd)

private theorem gain_nonneg (M : Matrix (Fin H.d) (Fin H.d) ℚ) : 0 ≤ H.gain M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem uniform_bound {r : ℝ} (hr : r ∈ H.gaussianRatesK k) :
    r ≤ (H.gain H.h11 + H.gain H.h12 + (H.gain H.h21 + H.gain H.h22)) / 4 := by
  obtain ⟨S₁,S₂,h₁,h₂,t₁,t₂,rfl⟩ := hr
  have ht (M : Matrix (Fin H.d) (Fin H.d) ℚ)
      {S : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ} (h : S.PosSemidef)
      (t : S.trace ≤ (H.d : ℝ) * k / 2) :=
    (H.trace_transfer M h).trans (mul_le_mul_of_nonneg_left t (H.gain_nonneg M))
  unfold gaussianRate
  rcases (show 0 ≤ 2 * (H.d : ℝ) * k by positivity).eq_or_lt with hz | hz
  · rw [← hz, div_zero]
    exact div_nonneg (add_nonneg (add_nonneg (H.gain_nonneg _) (H.gain_nonneg _))
      (add_nonneg (H.gain_nonneg _) (H.gain_nonneg _))) (by norm_num)
  apply (div_le_iff₀ hz).mpr
  refine (H.log_ratio_le h₁ h₂).trans ?_
  refine (add_le_add (add_le_add (ht H.h11 h₁ t₁) (ht H.h12 h₂ t₂))
    (add_le_add (ht H.h21 h₁ t₁) (ht H.h22 h₂ t₂))).trans_eq ?_
  ring

theorem gaussianRates_bddAbove : BddAbove H.gaussianRates := by
  refine ⟨(H.gain H.h11 + H.gain H.h12 + (H.gain H.h21 + H.gain H.h22)) / 4, ?_⟩
  rintro r ⟨k, _, hr⟩
  exact H.uniform_bound hr

theorem gaussianRatesK_nonempty (k : ℕ) : (H.gaussianRatesK k).Nonempty := by
  refine ⟨_, 0, 0, .zero, .zero, ?_, ?_, rfl⟩ <;> rw [trace_zero] <;> positivity

theorem gaussianK_le_gaussian (hk : 0 < k) : H.gaussianK k ≤ H.gaussian :=
  csSup_le_csSup H.gaussianRates_bddAbove (H.gaussianRatesK_nonempty k)
    (fun _ hr => ⟨k,hk,hr⟩)

theorem gaussianRate_le_gaussianK {r : ℝ} (hr : r ∈ H.gaussianRatesK k) :
    r ≤ H.gaussianK k :=
  le_csSup ⟨_, fun _ h => H.uniform_bound h⟩ hr

theorem gaussian_le_of_gaussianK_le {b : ℝ} (h : ∀ k, 0 < k → H.gaussianK k ≤ b) :
    H.gaussian ≤ b := by
  obtain ⟨r, hr⟩ := H.gaussianRatesK_nonempty 1
  refine csSup_le ⟨r,1,one_pos,hr⟩ ?_
  rintro x ⟨k,hk,hx⟩
  exact (H.gaussianRate_le_gaussianK hx).trans (h k hk)

private theorem psd_idempotent {P : Matrix (Fin n) (Fin n) ℝ}
    (hs : Pᵀ = P) (hp : P * P = P) : P.PosSemidef := by
  simpa [hs, hp] using posSemidef_conjTranspose_mul_self P

theorem projectorRate_le_gaussian (hk : 0 < k)
    (P : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ)
    (hs : Pᵀ = P) (hp : P * P = P) (ht : P.trace = (H.d : ℝ) * k / 2) :
    H.gaussianRate k P (1-P) ≤ H.gaussian := by
  apply le_trans _ (H.gaussianK_le_gaussian hk)
  apply H.gaussianRate_le_gaussianK
  refine ⟨P,1-P,psd_idempotent hs hp,psd_idempotent ?_ ?_,ht.le,?_,rfl⟩
  · simp [hs]
  · simp [sub_mul, mul_sub, hp]
  · rw [trace_sub, trace_one, Fintype.card_fin, Nat.cast_mul, ht]
    exact le_of_eq (by ring)


/-- The covariance constraint is compact in finite dimension. -/
theorem compact_covariances (n : ℕ) (b : ℝ) :
    IsCompact {S : Matrix (Fin n) (Fin n) ℝ | S.PosSemidef ∧ S.trace ≤ b} := by
  refine (isCompact_Icc (a := -(2*b)) (b := 2*b)).matrix.of_isClosed_subset
    (isClosed_setOfPred_posSemidef.inter
      (isClosed_le continuous_id.matrix_trace continuous_const)) ?_
  rintro S ⟨h,t⟩ i j
  constructor
  · linarith [entry_bound h i j 1 (-1)]
  · linarith [entry_bound h i j 1 1]

/-- At fixed length the supremum is attained, even for singular covariances. -/
theorem gaussianK_mem (k : ℕ) : H.gaussianK k ∈ H.gaussianRatesK k := by
  let V := Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ
  let D : Set V := {S | S.PosSemidef ∧ S.trace ≤ (H.d : ℝ) * k / 2}
  let f : V × V → ℝ := fun p => H.gaussianRate k p.1 p.2
  have hc : IsCompact D := compact_covariances _ _
  have hn : D.Nonempty := ⟨0, .zero, by rw [trace_zero]; positivity⟩
  have hf : ContinuousOn f (D ×ˢ D) := by
    have ct (M : Matrix (Fin H.d) (Fin H.d) ℚ) (g : V × V → V) (hg : Continuous g) :
        Continuous (fun p => H.transfer k M (g p)) :=
      (continuous_const.matrix_mul hg).matrix_mul continuous_const
    have ca := ct H.h11 Prod.fst continuous_fst
    have cb := ct H.h12 Prod.snd continuous_snd
    have cc := ct H.h21 Prod.fst continuous_fst
    have cd := ct H.h22 Prod.snd continuous_snd
    have cr : ContinuousOn (fun p : V × V => H.detRatio k p.1 p.2) (D ×ˢ D) := by
      have ci : Continuous (fun _ : V × V => (1 : V)) := continuous_const
      refine (((ci.add ca).add cb).matrix_det.mul
        ((ci.add cc).add cd).matrix_det).continuousOn.div
        (((ci.add cb).matrix_det.mul (ci.add cc).matrix_det).continuousOn) ?_
      intro p hp
      obtain ⟨hb,hc'⟩ := H.interference_det_pos hp.1.1 hp.2.1
      exact (mul_pos hb hc').ne'
    exact (cr.log fun p hp => (H.detRatio_pos hp.1.1 hp.2.1).ne').div_const _
  obtain ⟨p,hp,hm⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn) hf
  have hm' : IsGreatest (H.gaussianRatesK k) (f p) := by
    refine ⟨⟨p.1,p.2,hp.1.1,hp.2.1,hp.1.2,hp.2.2,rfl⟩, ?_⟩
    rintro r ⟨S₁,S₂,h₁,h₂,t₁,t₂,rfl⟩
    exact hm (a := (S₁,S₂)) ⟨⟨h₁,t₁⟩,⟨h₂,t₂⟩⟩
  rw [gaussianK, hm'.csSup_eq]
  exact hm'.1


/-- The maximum formula in the length corollary, with Gₖ divided by d. -/
theorem max_detRatio (hd : 0 < H.d) (hk : 0 < k) :
    IsGreatest {r : ℝ | ∃ S₁ S₂ : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ,
      S₁.PosSemidef ∧ S₂.PosSemidef ∧
      S₁.trace ≤ (H.d : ℝ) * k / 2 ∧ S₂.trace ≤ (H.d : ℝ) * k / 2 ∧
      r = H.detRatio k S₁ S₂}
    (Real.exp (2 * (H.d : ℝ) * k * H.gaussianK k)) := by
  constructor
  · obtain ⟨S₁,S₂,h₁,h₂,t₁,t₂,he⟩ := H.gaussianK_mem k
    exact ⟨S₁,S₂,h₁,h₂,t₁,t₂,by rw [he, H.gaussianRate_exp hd hk h₁ h₂]⟩
  · rintro r ⟨S₁,S₂,h₁,h₂,t₁,t₂,rfl⟩
    rw [← H.gaussianRate_exp hd hk h₁ h₂]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (H.gaussianRate_le_gaussianK ⟨S₁,S₂,h₁,h₂,t₁,t₂,rfl⟩)
      (H.normalization_pos hd hk).le)

end Capacity.Channel
