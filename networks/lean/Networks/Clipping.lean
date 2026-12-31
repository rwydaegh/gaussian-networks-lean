import Networks.Topology

/-!
# Joint clipping of the two scalar roots

A common cyclic permutation and a sign per coordinate give an exact
second-moment formula. A single fixed choice works for an arbitrary law
of the pair of indices. Rotating the second book and undoing the rotation
at its decoder preserves its Gaussian error.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory Letters.Channel
open scoped Classical RealInnerProductSpace

variable {n : ℕ}

namespace SignedShift

abbrev Signs (n : ℕ) := Fin n → Bool
abbrev Choice (n : ℕ) := Fin n × Signs n

def sign (s : Signs n) (i : Fin n) : ℝ := if s i then 1 else -1

@[simp] theorem sign_sq (s : Signs n) (i : Fin n) : sign s i ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

private def flip (i : Fin n) : Equiv.Perm (Signs n) :=
  Function.Involutive.toPerm (fun s j => if j = i then !(s j) else s j) (by
    intro s
    funext j
    by_cases h : j = i <;> simp [h])

private theorem signs_orthogonal {i j : Fin n} (h : i ≠ j) :
    ∑ s : Signs n, sign s i * sign s j = 0 := by
  have he := Equiv.sum_comp (flip i) (fun s => sign s i * sign s j)
  have hf (s : Signs n) : sign (flip i s) i * sign (flip i s) j = -(sign s i * sign s j) := by
    change sign (fun k => if k = i then !(s k) else s k) i *
      sign (fun k => if k = i then !(s k) else s k) j = _
    simp [sign, h.symm]
    cases s i <;> cases s j <;> simp
  simp only [hf, Finset.sum_neg_distrib] at he
  linarith

private theorem signs_moment (a : Fin n → ℝ) :
    ∑ s : Signs n, (∑ i, a i * sign s i) ^ 2 =
      (Fintype.card (Signs n) : ℝ) * ∑ i, a i ^ 2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have he (s : Signs n) : a i * sign s i * (a i * sign s i) = a i * a i := by
      rw [← sq, mul_pow, sign_sq, mul_one, sq]
    simp [he]
  · intro j _ hj
    have he (s : Signs n) : a j * sign s j * (a i * sign s i) =
        (a i * a j) * (sign s i * sign s j) := by ring
    simp only [he, ← Finset.mul_sum, signs_orthogonal hj.symm, mul_zero]
  · simp

private theorem coord_norm (x : Space n) : ∑ i, (x i)^2 = ‖x‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

variable [NeZero n]

/-- Rotate coordinates cyclically and then multiply by a diagonal sign matrix. -/
def rotate (d : Choice n) : Space n ≃ₗᵢ[ℝ] Space n := by
  let L : Space n →ₗᵢ[ℝ] Space n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => sign d.2 i * x (d.1 + i))
      map_add' := by
        intro x y
        ext i
        simp [mul_add]
      map_smul' := by
        intro r x
        ext i
        simp [mul_left_comm]
      norm_map' := by
        intro x
        have hsq : ‖(WithLp.toLp 2 (fun i => sign d.2 i * x (d.1 + i)) : Space n)‖^2 =
            ‖x‖^2 := by
          rw [← coord_norm, ← coord_norm]
          simp only [mul_pow, sign_sq, one_mul]
          exact Equiv.sum_comp (Equiv.addLeft d.1) (fun i => (x i)^2)
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  exact LinearIsometryEquiv.ofSurjective L
    ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp L.injective)

@[simp] theorem rotate_apply (d : Choice n) (x : Space n) (i : Fin n) :
    rotate d x i = sign d.2 i * x (d.1 + i) := rfl

/-- The expected squared inner product equals the product of the two
energies divided by the dimension, with no hypothesis on the vectors. -/
theorem sum_squared_inner (x y : Space n) :
    ∑ d : Choice n, ⟪x, rotate d y⟫ ^ 2 =
      (Fintype.card (Signs n) : ℝ) * (‖x‖^2 * ‖y‖^2) := by
  have he (k : Fin n) (s : Signs n) :
      ⟪x, rotate (k, s) y⟫ = ∑ i, (x i * y (k + i)) * sign s i := by
    simp only [PiLp.inner_apply, Real.inner_apply, rotate_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Fintype.sum_prod_type]
  simp only [he, signs_moment, ← Finset.mul_sum, mul_pow]
  congr 1
  rw [Finset.sum_comm]
  have hs (i : Fin n) : ∑ k, (y (k + i))^2 = ‖y‖^2 :=
    (Equiv.sum_comp (Equiv.addRight i) (fun j => (y j)^2)).trans (coord_norm y)
  simp only [← Finset.mul_sum, hs, ← Finset.sum_mul, coord_norm]

end SignedShift

/-- Either scalar root would exceed its own word ceiling. -/
def clips (x y : Space n) : Prop :=
  (n : ℝ) < ‖x + y‖^2 ∨ (n : ℝ) < ‖x - y‖^2

variable {p q : ℝ}

private theorem clip_indicator (hpq : p + q < 1)
    {x y : Space n} (hx : ‖x‖^2 ≤ (n : ℝ) * p) (hy : ‖y‖^2 ≤ (n : ℝ) * q) :
    (if clips x y then (1 : ℝ) else 0) * ((n : ℝ) * (1 - p - q))^2 ≤ 4 * ⟪x, y⟫^2 := by
  have hd : 0 ≤ (n : ℝ) * (1 - p - q) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  split
  next h =>
    rw [one_mul]
    rcases h with ha | hs
    · rw [norm_add_sq_real] at ha
      have hl : (n : ℝ) * (1 - p - q) ≤ 2 * ⟪x, y⟫ := by linarith
      exact (pow_le_pow_left₀ hd hl 2).trans_eq (by ring)
    · rw [norm_sub_sq_real] at hs
      have hl : (n : ℝ) * (1 - p - q) ≤ -(2 * ⟪x, y⟫) := by linarith
      exact (pow_le_pow_left₀ hd hl 2).trans_eq (by ring)
  · rw [zero_mul]
    positivity

open SignedShift

private theorem clips_sum [NeZero n] (hn : 0 < n) (hpq : p + q < 1)
    {x y : Space n} (hx : ‖x‖^2 ≤ (n : ℝ) * p) (hy : ‖y‖^2 ≤ (n : ℝ) * q) :
    (∑ d : Choice n, if clips x (rotate d y) then (1 : ℝ) else 0) ≤
      ∑ _ : Choice n, 4 * p * q / ((n : ℝ) * (1 - p - q)^2) := by
  have hd : 0 < 1 - p - q := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < ((n : ℝ) * (1 - p - q))^2 by positivity)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun d _ =>
    clip_indicator hpq hx (y := rotate d y) (by simpa using hy))).trans ?_
  rw [← Finset.mul_sum, sum_squared_inner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hmul := mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul
    (Nat.cast_nonneg (Fintype.card (Signs n)))) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  field_simp

/-- The selected signed shift is common to the entire book. The two
waveforms can be arbitrarily dependent functions of a common sample. -/
theorem exists_signed_shift [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y : Ω → Space n)
    (mx : Measurable x) (my : Measurable y) (hpq : p + q < 1)
    (hx : ∀ i, ‖x i‖^2 ≤ (n : ℝ) * p) (hy : ∀ i, ‖y i‖^2 ≤ (n : ℝ) * q) :
    ∃ d : Choice n, μ.real {i | clips (x i) (rotate d (y i))} ≤
      4 * p * q / ((n : ℝ) * (1 - p - q)^2) := by
  let E (d : Choice n) := {i | clips (x i) (rotate d (y i))}
  have hm (d : Choice n) : MeasurableSet (E d) := by
    have my' := (rotate d).continuous.measurable.comp my
    have mn : Measurable (fun _ : Ω => (n : ℝ)) := measurable_const
    exact (measurableSet_lt mn ((mx.add my').norm.pow_const 2)).union
      (measurableSet_lt mn ((mx.sub my').norm.pow_const 2))
  let C := 4 * p * q / ((n : ℝ) * (1 - p - q)^2)
  have he : ∑ d, μ.real (E d) ≤ ∑ _ : Choice n, C := by
    have hi (d : Choice n) (_ : d ∈ Finset.univ) : Integrable ((E d).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const 1).indicator (hm d)
    calc
      _ = ∫ i, ∑ d, (E d).indicator (1 : Ω → ℝ) i ∂μ := by
        rw [integral_finsetSum _ hi]
        exact Finset.sum_congr rfl fun d _ => (integral_indicator_one (hm d)).symm
      _ ≤ ∫ _ : Ω, ∑ _ : Choice n, C ∂μ := by
        apply integral_mono (integrable_finsetSum _ hi) (integrable_const _)
        intro i
        simpa only [Set.indicator, E, Set.mem_ofPred, Pi.one_apply, C] using
          clips_sum (NeZero.pos n) hpq (hx i) (hy i)
      _ = _ := by simp
  obtain ⟨d, _, hd⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he
  exact ⟨d, hd⟩

/-- Simultaneous rotation of one book and its decoder preserves its exact
average Gaussian error, under any law of the original labels. -/
theorem gaussian_rotated_error {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [MeasurableEq A] (μ : Measure M) [IsProbabilityMeasure μ]
    (a : M → A) (x : M → Space n) (dec : Space n → A)
    (ma : Measurable a) (mx : Measurable x) (md : Measurable dec)
    (r : ℝ) (U : Space n ≃ₗᵢ[ℝ] Space n) :
    (μ.prod (stdGaussian (Space n))).real
        {w | (dec ∘ U.symm) (r • U (x w.1) + w.2) ≠ a w.1} =
      (μ.prod (stdGaussian (Space n))).real
        {w | dec (r • x w.1 + w.2) ≠ a w.1} := by
  have hp : MeasurePreserving U.symm (stdGaussian (Space n)) (stdGaussian (Space n)) :=
    ⟨U.symm.continuous.measurable, stdGaussian_map U.symm⟩
  have hs : MeasurableSet {w : M × Space n | dec (r • x w.1 + w.2) ≠ a w.1} :=
    (measurableSet_eq_fun
      (md.comp (((mx.comp measurable_fst).const_smul r).add measurable_snd))
      (ma.comp measurable_fst)).compl
  rw [← ((MeasurePreserving.id μ).prod hp).measureReal_preimage hs.nullMeasurableSet]
  simp only [Function.comp_apply, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The two scalar roots send the clipped sum and difference, respectively.
The labels may be dependent. Each error is bounded by the corresponding
original book error plus the same joint clipping penalty. -/
theorem scalar_root_books {M A B : Type} [Fintype M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    (a : M → A) (b : M → B) (x : A → Space n) (y : B → Space n)
    (dj : Space n → A) (dz : Space n → B) {g h p q ε δ : ℝ} (hn : 0 < n)
    (hpq : p + q < 1) (hx : ∀ i, ‖x i‖ ^ 2 ≤ (n : ℝ) * p)
    (hy : ∀ i, ‖y i‖ ^ 2 ≤ (n : ℝ) * q) (hj : Measurable dj) (hz : Measurable dz)
    (ej : ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
      {w | dj (g • x (a w.1) + w.2) ≠ a w.1} ≤ ε)
    (ez : ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
      {w | dz (h • y (b w.1) + w.2) ≠ b w.1} ≤ ε)
    (hδ : ε + 4 * p * q / ((n : ℝ) * (1 - p - q)^2) ≤ δ) :
    ∃ (X Y : M → Space n) (dj : Space n → A) (dz : Space n → B),
      (∀ i, ‖X i‖^2 ≤ (n : ℝ)) ∧ (∀ i, ‖Y i‖^2 ≤ (n : ℝ)) ∧
      Measurable dj ∧ Measurable dz ∧
      ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
        {w | dj (g • halfSum (X w.1) (Y w.1) + w.2) ≠ a w.1} ≤ δ ∧
      ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
        {w | dz (h • halfDiff (X w.1) (Y w.1) + w.2) ≠ b w.1} ≤ δ := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let μ := (Letters.Fano.uniform M).prod (stdGaussian (Space n))
  obtain ⟨d, hd⟩ := exists_signed_shift μ (fun w => x (a w.1)) (fun w => y (b w.1))
    ((measurable_of_finite (x ∘ a)).comp measurable_fst)
    ((measurable_of_finite (y ∘ b)).comp measurable_fst) hpq
    (fun w => hx (a w.1)) (fun w => hy (b w.1))
  let U := rotate d
  let X (i : M) := clip (x (a i) + U (y (b i)))
  let Y (i : M) := clip (x (a i) - U (y (b i)))
  let E := {w : M × Space n | clips (x (a w.1)) (U (y (b w.1)))}
  have he (w : M × Space n) (hw : w ∉ E) :
      halfSum (X w.1) (Y w.1) = x (a w.1) ∧ halfDiff (X w.1) (Y w.1) = U (y (b w.1)) := by
    exact clip_correct _ _ (le_of_not_gt fun h => hw (Or.inl h))
      (le_of_not_gt fun h => hw (Or.inr h))
  have hz' : μ.real {w | (dz ∘ U.symm) (h • U (y (b w.1)) + w.2) ≠ b w.1} ≤ ε :=
    (gaussian_rotated_error (Letters.Fano.uniform M) b (y ∘ b) dz (measurable_of_finite _)
      (measurable_of_finite _) hz h U).trans_le ez
  have bound {S T : Set (M × Space n)} (ht : μ.real T ≤ ε)
      (hsub : ∀ w ∈ S, w ∉ E → w ∈ T) : μ.real S ≤ δ := by
    have hu : S ⊆ T ∪ E := fun w hw => or_iff_not_imp_right.mpr (hsub w hw)
    exact (measureReal_mono hu).trans ((measureReal_union_le T E).trans
      ((add_le_add ht hd).trans hδ))
  refine ⟨X, Y, dj, dz ∘ U.symm, fun _ => clip_energy _, fun _ => clip_energy _, hj,
    hz.comp U.symm.continuous.measurable, ?_, ?_⟩
  · apply bound ej
    intro w hw hu
    simpa only [Set.mem_ofPred_eq, (he w hu).1] using hw
  · apply bound hz'
    intro w hw hu
    simpa only [Set.mem_ofPred_eq, (he w hu).2] using hw

end Networks.Parity
