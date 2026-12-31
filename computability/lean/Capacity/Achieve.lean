import Capacity.GaussianEntropy
import Capacity.Approx
import Capacity.Extract
import Capacity.Operational
import Capacity.Gaussian
import Letters.PackingCode

/-! Achievability by independent random codebooks. The two receivers see
different linear images of exactly the same books. Only the private layer
of the packing theorem carries messages. -/
noncomputable section

namespace Capacity.Channel

open MeasureTheory Filter Letters Letters.Packing Letters.Channel
open scoped Topology Matrix

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

private def singleSender (p : Entropy.Law I) (U : I → Space n) : Sender n :=
  letI : MeasurableSpace I := ⊤
  { W := Unit
    I := I
    r := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    q := fun _ => p
    X := U }

private theorem single_energy (p : Entropy.Law I) (U : I → Space n) :
    (∫ i, ‖(singleSender p U).X i.2‖ ^ 2 ∂(singleSender p U).joint.dist) =
      ∑ i, p.prob i * ‖U i‖ ^ 2 := by
  rw [Entropy.Law.integral_dist, Fintype.sum_prod_type]
  change (∑ _ : Unit, ∑ i, ((1 : ℝ) * p.prob i) • ‖U i‖ ^ 2) = _
  simp

private abbrev imageSender (A : Matrix (Fin n) (Fin n) ℝ) (u : Sender n) : Sender n :=
  {u with X := fun i => A.toEuclideanLin (u.X i)}

private theorem private_info (A B : Matrix (Fin n) (Fin n) ℝ)
    (p : Entropy.Law I) (q : Entropy.Law J) (U : I → Space n) (V : J → Space n)
    (s t : Bool) :
    (imageSender A (singleSender p U)).output (imageSender B (singleSender q V)) 1 s t -
      (imageSender B (singleSender q V)).residual 1 =
    Entropy.entropy (ShiftLaw.mix p q)
        (fun ij => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2)) -
      Entropy.entropy q (fun j => B.toEuclideanLin (V j)) := by
  have hm (C : Matrix (Fin n) (Fin n) ℝ) {K : Type} [Fintype K]
      (r : Entropy.Law K) (W : K → Space n) (i : Bool)
      (w : (imageSender C (singleSender r W)).W) :
      (imageSender C (singleSender r W)).selected i w = r := by
    cases i
    · simp only [Sender.selected, Bool.false_eq_true, ite_false]
      change (singleSender r (fun i => C.toEuclideanLin (W i))).marginal = r
      cases r with
      | mk prob nonneg total =>
        unfold Sender.marginal
        congr 1
        funext i
        change (∑ _ : Unit, (1 : ℝ) * prob i) = prob i
        simp
    · rfl
  simp only [Sender.output, Sender.residual, hm, one_smul]
  change (∑ _ : Unit, 1 * ∑ _ : Unit, 1 * Entropy.entropy (ShiftLaw.mix p q)
      (fun ij => A.toEuclideanLin (U ij.1) + B.toEuclideanLin (V ij.2))) -
    (∑ _ : Unit, 1 * Entropy.entropy q (fun j => B.toEuclideanLin (V j))) = _
  simp

private def ReliableReceiver (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Sender n)
    (s p : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ m : ℕ,
    let C := Fin (size m n 0)
    let P := Fin (size m n s)
    let R := Fin (size m n p)
    ∃ read : u.Book C P m × v.Book C R m → (Fin m → Space n) → C × P,
      (∀ w, Measurable (read w)) ∧ ∀ i j, (u.blockLaw v C P C R m).real
        {w | read w.1 ((fun t => A.toEuclideanLin (u.word w.1.1 i t)) +
          (fun t => B.toEuclideanLin (v.word w.1.2 j t)) + w.2) ≠ i} ≤ f m

private theorem reliable (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Sender n)
    (hn : 0 < n) {s δ : ℝ} (p : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ)
    (h : ∀ i j, 0 < rate n s 0 0 i j → rate n s 0 0 i j + δ <
      (imageSender A u).output (imageSender B v) 1 i j - (imageSender B v).residual 1) :
    ReliableReceiver A B u v s p := by
  let x := imageSender A u
  let y := imageSender B v
  refine ⟨_, receiverRisk_tendsto x y hs le_rfl le_rfl hδ h, ?_⟩
  intro m
  let := size_nonempty m n hs
  let := size_nonempty m n (le_refl (0 : ℝ))
  have hc (i j : Bool) (hc : 0 < count (Fin (size m n 0)) (Fin (size m n s))
      (Fin (size m n 0)) i j) : 0 < rate n s 0 0 i j := by
    refine lt_of_le_of_ne (rate_nonneg hs le_rfl le_rfl n i j) fun h => ?_
    exact hc.ne' (count_zero hn hs le_rfl le_rfl m h.symm)
  refine ⟨decoder x y 1 (rate n s 0 0) δ m, measurable_decoder_fixed x y 1 (rate n s 0 0) δ m, ?_⟩
  intro i j
  have he := decoder_error x y 1 (rate n s 0 0) δ m i j hc
  simp only [one_smul] at he
  exact he

private def sendRate (n : ℕ) (I δ : ℝ) := 2 * max (I - 2*δ) 0 / n

private theorem sendRate_nonneg (I δ : ℝ) : 0 ≤ sendRate n I δ :=
  div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (Nat.cast_nonneg _)

private theorem sendRate_margin (hn : 0 < n) (I : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (i j : Bool) (h : 0 < rate n (sendRate n I δ) 0 0 i j) :
    rate n (sendRate n I δ) 0 0 i j + δ < I := by
  have he : rate n (sendRate n I δ) 0 0 i j = max (I - 2*δ) 0 := by
    cases i <;> cases j <;> simp only [rate, add_zero, sendRate] <;> field_simp
  rw [he] at h ⊢
  have hp := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  rw [max_eq_left hp.le]
  linarith

variable (H : Capacity.Channel) {k : ℕ}

private theorem combine (hd : 0 < H.d) (hk : 0 < k)
    (u v : Sender (H.d*k)) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hU : (∫ i, ‖u.X i.2‖ ^ 2 ∂u.joint.dist) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (hV : (∫ i, ‖v.X i.2‖ ^ 2 ∂v.joint.dist) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (h₁ : ReliableReceiver (H.lift k H.h11) (H.lift k H.h12) u v s p)
    (h₂ : ReliableReceiver (H.lift k H.h22) (H.lift k H.h21) v u p s) :
    (s / 2, p / 2) ∈ H.region := by
  obtain ⟨f, hf, h₁⟩ := h₁
  obtain ⟨g, hg, h₂⟩ := h₂
  have hn := Nat.mul_pos hd hk
  have he : Tendsto (fun m => f m + g m + u.powerRisk (1/2) m + v.powerRisk (1/2) m)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      (((hf.add hg).add (u.powerRisk_tendsto hU)).add (v.powerRisk_tendsto hV))
  have hx := tendsto_message_rate hn hs (le_refl (0 : ℝ))
  have hy := tendsto_message_rate hn hp (le_refl (0 : ℝ))
  rw [add_zero] at hx hy
  refine ⟨by positivity, by positivity, ?_⟩
  intro ε hε N
  obtain ⟨m, hm, hmN, hr, ht, herr⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((eventually_ge_atTop N).and ((hx.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
      ((hy.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
        (he.eventually (gt_mem_nhds hε)))))).exists
  let := size_nonempty m (H.d*k) hs
  let := size_nonempty m (H.d*k) hp
  let := size_nonempty m (H.d*k) (le_refl (0 : ℝ))
  obtain ⟨d, hd, hd'⟩ := h₁ m
  obtain ⟨e, he, he'⟩ := h₂ m
  obtain ⟨U, V, hu, hv, hU', hV', hw⟩ := H.extract_code k u v d e hd he hd' he'
  refine ⟨k*m, Nat.mul_pos hk hm, hmN.trans (Nat.le_mul_of_pos_left _ hk),
    U, V, hu, hv, ?_, ?_, hw.trans herr.le⟩
  · rw [hU']
    exact hr.le
  · rw [hV']
    exact ht.le

private theorem sum_after_margin {a b C : ℝ} (hn : 0 < n)
    (h : ∀ δ : ℝ, 0 < δ → sendRate n a δ / 2 + sendRate n b δ / 2 ≤ C) :
    a + b ≤ (n : ℝ) * C := by
  by_contra! hlt
  let δ := (a + b - (n : ℝ) * C) / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h' := mul_le_mul_of_nonneg_left (h δ hδ) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have he (x : ℝ) : (n : ℝ) * (sendRate n x δ / 2) = max (x - 2*δ) 0 := by
    unfold sendRate
    field_simp
  rw [mul_add, he, he] at h'
  have hu := (add_le_add (le_max_left _ _) (le_max_left _ _)).trans h'
  dsimp [δ] at hu
  linarith

/-- Two independent finite laws under strict mean energy constraints
give an operational lower bound. Information is measured in nats per word. -/
theorem finiteInfo_le (hd : 0 < H.d) (hk : 0 < k) (p : Entropy.Law I)
    (q : Entropy.Law J) (U : I → Space (H.d*k)) (V : J → Space (H.d*k))
    (hU : (∑ i, p.prob i * ‖U i‖ ^ 2) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (hV : (∑ j, q.prob j * ‖V j‖ ^ 2) < ((H.d*k : ℕ) : ℝ) * (1/2)) :
    finiteInfo (H.lift k H.h11) (H.lift k H.h12) p q U V +
      finiteInfo (H.lift k H.h22) (H.lift k H.h21) q p V U ≤ ((H.d*k : ℕ) : ℝ) * H.capacity := by
  have hn := Nat.mul_pos hd hk
  apply sum_after_margin hn
  intro δ hδ
  apply H.sum_le_capacity hd (z := (_, _))
  refine H.combine hd hk (singleSender p U) (singleSender q V)
    (sendRate_nonneg _ _) (sendRate_nonneg _ _) ?_ ?_ ?_ ?_
  · rwa [single_energy]
  · rwa [single_energy]
  · refine reliable _ _ _ _ hn _ (sendRate_nonneg _ _) hδ ?_
    intro i j h
    rw [private_info]
    exact sendRate_margin hn _ hδ i j h
  · refine reliable _ _ _ _ hn _ (sendRate_nonneg _ _) hδ ?_
    intro i j h
    rw [private_info]
    exact sendRate_margin hn _ hδ i j h

open ProbabilityTheory

/-- Each sender applies a measurable transformation to an independent
standard Gaussian seed. The finite approximation uses one quantizer at
both receivers and controls the actual transmitted energy. -/
theorem smoothedInfo_le (hd : 0 < H.d) (hk : 0 < k)
    (X Y : Space (H.d*k) → Space (H.d*k)) (hX : Measurable X) (hY : Measurable Y)
    (eX : Integrable (fun x => ‖X x‖ ^ 2) (stdGaussian (Space (H.d*k))))
    (eY : Integrable (fun y => ‖Y y‖ ^ 2) (stdGaussian (Space (H.d*k))))
    (pX : (∫ x, ‖X x‖ ^ 2 ∂stdGaussian (Space (H.d*k))) < ((H.d*k : ℕ) : ℝ) * (1/2))
    (pY : (∫ y, ‖Y y‖ ^ 2 ∂stdGaussian (Space (H.d*k))) < ((H.d*k : ℕ) : ℝ) * (1/2)) :
    smoothedInfo (H.lift k H.h11) (H.lift k H.h12) X Y +
      smoothedInfo (H.lift k H.h22) (H.lift k H.h21) Y X ≤ ((H.d*k : ℕ) : ℝ) * H.capacity := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨I, J, fi, fj, p, q, U, V, hu, hv, hl⟩ :=
    finite_approximation (H.lift k H.h11) (H.lift k H.h12) (H.lift k H.h21) (H.lift k H.h22)
      X Y hX hY eX eY pX pY hε
  exact sub_le_iff_le_add.mp (hl.trans (H.finiteInfo_le hd hk p q U V hu hv))

variable {S T : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ}

private theorem tendsto_rate (hS : S.PosSemidef) (hT : T.PosSemidef) :
    Tendsto (fun r : ℝ => H.gaussianRate k (r • S) (r • T)) (𝓝[<] 1)
      (𝓝 (H.gaussianRate k S T)) := by
  let V := Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ
  have ct (M : Matrix (Fin H.d) (Fin H.d) ℚ) (U : V) :
      Continuous (fun r : ℝ => H.transfer k M (r • U)) :=
    (continuous_const.matrix_mul (continuous_id.smul continuous_const)).matrix_mul continuous_const
  have ca := ct H.h11 S
  have cb := ct H.h12 T
  have cc := ct H.h21 S
  have cd := ct H.h22 T
  have ci : Continuous (fun _ : ℝ => (1 : V)) := continuous_const
  have cr : ContinuousAt (fun r : ℝ => H.detRatio k (r • S) (r • T)) 1 := by
    refine (((ci.add ca).add cb).matrix_det.mul
      ((ci.add cc).add cd).matrix_det).continuousAt.div
      (((ci.add cb).matrix_det.mul (ci.add cc).matrix_det).continuousAt) ?_
    obtain ⟨hb,hc⟩ := H.interference_det_pos hS hT
    simpa only [one_smul] using (mul_pos hb hc).ne'
  have cg : ContinuousAt (fun r : ℝ => H.gaussianRate k (r • S) (r • T)) 1 := by
    refine (cr.log ?_).div_const _
    simpa only [one_smul] using (H.detRatio_pos hS hT).ne'
  simpa only [one_smul] using cg.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))

private theorem gaussian_information (hS : S.PosSemidef) (hT : T.PosSemidef) :
    smoothedInfo (H.lift k H.h11) (H.lift k H.h12) (gaussianInput S) (gaussianInput T) +
      smoothedInfo (H.lift k H.h22) (H.lift k H.h21) (gaussianInput T) (gaussianInput S) =
      Real.log (H.detRatio k S T) / 2 := by
  obtain ⟨hb,hc⟩ := H.interference_det_pos hS hT
  have ha := one_pos.trans_le
    (det_noise_ge_one ((H.transfer_psd H.h11 hS).add (H.transfer_psd H.h12 hT)))
  have hd := one_pos.trans_le
    (det_noise_ge_one ((H.transfer_psd H.h21 hS).add (H.transfer_psd H.h22 hT)))
  rw [← add_assoc] at ha hd
  have h₁ := entropy_gaussianInput_pair (H.lift k H.h11) (H.lift k H.h12) hS hT
  have h₂ := entropy_gaussianInput_pair (H.lift k H.h22) (H.lift k H.h21) hT hS
  unfold propagatedGaussian at h₁ h₂
  rw [smoothedInfo, smoothedInfo, h₁, h₂, entropy_gaussianInput _ hS, entropy_gaussianInput _ hT,
    detRatio, Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne',
    Real.log_mul ha.ne' hd.ne', Real.log_mul hb.ne' hc.ne']
  rw [add_right_comm (1 : Matrix (Fin (H.d*k)) (Fin (H.d*k)) ℝ)
    (H.transfer k H.h21 S) (H.transfer k H.h22 T)]
  unfold transfer
  ring

private theorem gaussianRate_le_strict (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace < (H.d : ℝ) * k / 2) (hV : T.trace < (H.d : ℝ) * k / 2) :
    H.gaussianRate k S T ≤ H.capacity := by
  have h := H.smoothedInfo_le hd hk (gaussianInput S) (gaussianInput T)
    (measurable_gaussianInput S) (measurable_gaussianInput T)
    (integrable_gaussianInput S) (integrable_gaussianInput T)
    (by rw [energy_gaussianInput hS, Nat.cast_mul, ← div_eq_mul_one_div]; exact hU)
    (by rw [energy_gaussianInput hT, Nat.cast_mul, ← div_eq_mul_one_div]; exact hV)
  rw [H.gaussian_information hS hT, Nat.cast_mul] at h
  rw [gaussianRate, div_le_iff₀ (H.normalization_pos hd hk)]
  linarith only [h]

/-- Every admissible covariance pair gives a lower bound, including
singular covariances and exact equality in the trace constraints. -/
theorem gaussianRate_le_capacity (hd : 0 < H.d) (hk : 0 < k)
    (hS : S.PosSemidef) (hT : T.PosSemidef)
    (hU : S.trace ≤ (H.d : ℝ) * k / 2) (hV : T.trace ≤ (H.d : ℝ) * k / 2) :
    H.gaussianRate k S T ≤ H.capacity := by
  apply le_of_tendsto (H.tendsto_rate hS hT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  have h₀ : 0 ≤ r := le_of_lt hr'
  have h₁ : r * ((H.d : ℝ) * k / 2) < (H.d : ℝ) * k / 2 :=
    mul_lt_of_lt_one_left (by positivity) hr
  apply H.gaussianRate_le_strict hd hk (hS.smul h₀) (hT.smul h₀)
  · rw [Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hU h₀).trans_lt h₁
  · rw [Matrix.trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hV h₀).trans_lt h₁

/-- Gaussian coding, normalized by the number of real coordinates. -/
theorem gaussian_le_capacity (hd : 0 < H.d) : H.gaussian ≤ H.capacity := by
  apply H.gaussian_le_of_gaussianK_le
  intro k hk
  obtain ⟨S,T,hS,hT,hU,hV,he⟩ := H.gaussianK_mem k
  rw [he]
  exact H.gaussianRate_le_capacity hd hk hS hT hU hV

end Capacity.Channel
