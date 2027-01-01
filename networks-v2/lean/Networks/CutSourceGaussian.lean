import Networks.RelayPower
import Networks.AccountingCut

/-! A rotation across the receiver index preserves independent white noise. -/

noncomputable section

namespace Networks.SourceCut

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory WithLp
open scoped ENNReal Classical

variable {J : Type} [Fintype J] {n : ℕ}

private abbrev Rows (J : Type) (n : ℕ) := J → Space n
private abbrev L2Rows (J : Type) (n : ℕ) := PiLp 2 (fun _ : J => Space n)

private def columns (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (x : Rows J n) : Rows J n :=
  fun i => toLp 2 (fun t => e (toLp 2 (fun j => x j t)) i)

private theorem columns_column (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (x : Rows J n) (t : Fin n) :
    (toLp 2 (fun i => columns e x i t) : EuclideanSpace ℝ J) =
      e (toLp 2 (fun i => x i t)) := by
  ext i
  rfl

private theorem columns_add (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J)
    (x y : Rows J n) :
    columns e (x + y) = columns e x + columns e y := by
  funext i
  ext t
  change e (toLp 2 (fun j => x j t) + toLp 2 (fun j => y j t)) i = _
  rw [map_add]
  rfl

private def columnsIso (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    L2Rows J n ≃ₗᵢ[ℝ] L2Rows J n where
  toFun x := toLp 2 (columns e (ofLp x))
  invFun x := toLp 2 (columns e.symm (ofLp x))
  left_inv x := by
    apply (WithLp.ofLp_injective 2)
    funext i
    ext t
    change e.symm (toLp 2 (fun j => columns e (ofLp x) j t)) i = _
    rw [columns_column, e.symm_apply_apply]
  right_inv x := by
    apply (WithLp.ofLp_injective 2)
    funext i
    ext t
    change e (toLp 2 (fun j => columns e.symm (ofLp x) j t)) i = _
    rw [columns_column, e.apply_symm_apply]
  map_add' x y := by
    apply (WithLp.ofLp_injective 2)
    exact columns_add e (ofLp x) (ofLp y)
  map_smul' a x := by
    apply (WithLp.ofLp_injective 2)
    funext i
    ext t
    change e (a • toLp 2 (fun j => ofLp x j t)) i = _
    rw [map_smul]
    rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(toLp 2 (columns e (ofLp x)) : L2Rows J n)‖ ^ 2 = ‖x‖ ^ 2
    simp only [PiLp.norm_sq_eq_of_L2 (fun _ : J => Space n)]
    simp only [Space, EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i : J => fun t : Fin n => (ofLp x i t) ^ 2)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i => columns e (ofLp x) i t)),
      ← EuclideanSpace.real_norm_sq_eq (toLp 2 (fun i => ofLp x i t)),
      columns_column, e.norm_map]

/-- Independent standard white noise at all receivers. -/
def receiverNoise (J : Type) [Fintype J] (n : ℕ) : Measure (Rows J n) :=
  Measure.pi (fun _ : J => stdGaussian (Space n))

instance receiverNoise_probability : IsProbabilityMeasure (receiverNoise J n) := by
  unfold receiverNoise
  infer_instance

private theorem white_l2 :
    (receiverNoise J n).map (toLp 2) = stdGaussian (L2Rows J n) := by
  apply Measure.ext_of_charFun (E := L2Rows J n)
  funext t
  simp_rw [receiverNoise, charFun_pi, charFun_stdGaussian, ← Complex.exp_sum, ← Complex.ofReal_pow,
    PiLp.norm_sq_eq_of_L2 (fun _ : J => Space n) t]
  simp [Finset.sum_div, neg_div]

private theorem measurable_columns (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    Measurable (columns (n := n) e) :=
  (MeasurableEquiv.toLp 2 (Rows J n)).symm.measurable.comp
    ((columnsIso (n := n) e).continuous.measurable.comp
      (MeasurableEquiv.toLp 2 (Rows J n)).measurable)

private theorem white_columns (e : EuclideanSpace ℝ J ≃ₗᵢ[ℝ] EuclideanSpace ℝ J) :
    MeasurePreserving (columns (n := n) e) (receiverNoise J n) (receiverNoise J n) := by
  let L := MeasurableEquiv.toLp 2 (Rows J n)
  have he : MeasurePreserving L (receiverNoise J n) (stdGaussian (L2Rows J n)) :=
    ⟨L.measurable, white_l2⟩
  have hc : MeasurePreserving (columnsIso (n := n) e)
      (stdGaussian (L2Rows J n)) (stdGaussian (L2Rows J n)) :=
    ⟨(columnsIso e).continuous.measurable, stdGaussian_map _⟩
  exact he.symm.comp (hc.comp he)

private theorem exists_gain_basis (a : EuclideanSpace ℝ J) (j : J) :
    ∃ b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J), a = ‖a‖ • b j := by
  by_cases ha : a = 0
  · exact ⟨EuclideanSpace.basisFun J ℝ, by simp [ha]⟩
  let v : EuclideanSpace ℝ J := ‖a‖⁻¹ • a
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hp.ne']
  have ho : Orthonormal ℝ (({j} : Set J).domRestrict (fun _ => v)) := by
    refine orthonormal_iff_ite.mpr fun i k => ?_
    have he : i = k := Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
      (Set.mem_singleton_iff.mp k.property).symm)
    subst k
    simp [Set.domRestrict, hv]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he := hb j (Set.mem_singleton j)
  exact ⟨b, by rw [he]; simp [v, smul_smul, hp.ne']⟩

private def signalRows (a : J → ℝ) (x : Space n) : Rows J n := fun i => a i • x

private theorem columns_signalRows (b : OrthonormalBasis J ℝ (EuclideanSpace ℝ J))
    {a : EuclideanSpace ℝ J} {j : J} (ha : a = ‖a‖ • b j) (x : Space n) :
    columns b.repr (signalRows a x) = fun i => if i = j then ‖a‖ • x else 0 := by
  have he (t : Fin n) :
      (toLp 2 (fun k => (signalRows a x k) t) : EuclideanSpace ℝ J) = x t • a := by
    ext k
    exact mul_comm _ _
  funext i
  ext t
  change b.repr (toLp 2 (fun k => signalRows a x k t)) i = _
  rw [he, map_smul, show b.repr a = ‖a‖ • EuclideanSpace.single j 1 by
    conv_lhs => rw [ha]
    rw [map_smul, OrthonormalBasis.repr_self]]
  by_cases hi : i = j
  · subst i
    simp [mul_comm]
  · simp [hi]


/-- Join relay and sink noise, using `none` for the sink. -/
def joinRows {ι : Type} (p : (ι → Space n) × Space n) : Option ι → Space n :=
  fun i => i.elim p.2 p.1

theorem measurable_joinRows {ι : Type} : Measurable (joinRows (n := n) (ι := ι)) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact measurable_snd
  | some i => exact (measurable_pi_apply i).comp measurable_fst

theorem measurePreserving_joinRows {ι : Type} [Fintype ι] :
    MeasurePreserving (joinRows (n := n) (ι := ι))
      ((receiverNoise ι n).prod (stdGaussian (Space n))) (receiverNoise (Option ι) n) := by
  refine ⟨measurable_joinRows, ?_⟩
  have he : joinRows (n := n) (ι := ι) =
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Space n)).symm := by
    funext p i
    cases i <;> rfl
  rw [he]
  exact Measure.pi_map_piOptionEquivProd (fun _ : Option ι => stdGaussian (Space n))

/-- The information of two statistics is unchanged when both are pulled back
through a measure-preserving map. -/
theorem info_pullback {Ω Ω' A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {X : Ω' → A} {Y : Ω' → B}
    (hX : Measurable X) (hY : Measurable Y) :
    info μ (X ∘ f) (Y ∘ f) = info ν X Y := by
  unfold info
  rw [← hf.map_eq, Measure.map_map hX hf.measurable, Measure.map_map hY hf.measurable,
    Measure.map_map (hX.prodMk hY) hf.measurable]
  rfl

/-- All source observations before relay interference is added. -/
def sourceRows {A J : Type} (a : J → ℝ) (send : A → Space n)
    (w : A × Rows J n) : Rows J n :=
  signalRows a (send w.1) + w.2

theorem measurable_sourceRows {A J : Type} [MeasurableSpace A]
    (a : J → ℝ) {send : A → Space n} (hs : Measurable send) :
    Measurable (sourceRows a send) := by
  apply Measurable.of_eval
  intro i
  exact ((hs.comp measurable_fst).const_smul (a i)).add
    ((measurable_pi_apply i).comp measurable_snd)

private theorem scalar_info_bound {A : Type} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {send : A → Space n}
    (hs : Measurable send) (hi : Integrable (fun a => ‖send a‖ ^ 2) ν)
    (hp : (∫ a, ‖send a‖ ^ 2 ∂ν) ≤ (n : ℝ)) (hn : 0 < n) (q : ℝ) :
    let I := info (ν.prod (stdGaussian (Space n))) Prod.fst
      (fun p => q • send p.1 + p.2)
    I ≠ ∞ ∧ I.toReal / (n : ℝ) ≤ Real.log (1 + q ^ 2) / 2 := by
  let γ := stdGaussian (Space n)
  let μ := ν.prod γ
  let X : A × Space n → Space n := fun p => q • send p.1
  have hm : Measurable (fun a => q • send a) := hs.const_smul q
  have hX : Measurable X := hm.comp measurable_fst
  have iX : Integrable (fun p => ‖X p‖ ^ 2) μ := by
    simp only [X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact (hi.const_mul _).comp_fst γ
  have hd : IndepFun (fun w : A × Space n => (w.1, X w)) Prod.snd μ :=
    indepFun_prod (measurable_id.prodMk hm) measurable_id
  have hg := Parity.info_gaussian measurable_fst hX measurable_snd hm
    (measurePreserving_snd (μ := ν)).map_eq rfl hd iX
  refine ⟨hg.1, ?_⟩
  change (info μ Prod.fst (fun p => X p + p.2)).toReal / (n : ℝ) ≤ _
  rw [hg.2]
  have hq : wordPower μ n X ≤ q ^ 2 := by
    simp only [wordPower, X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      integral_const_mul, mul_div_assoc]
    rw [show μ = ν.prod γ from rfl, integral_fun_fst (fun m => ‖send m‖ ^ 2),
      probReal_univ, one_smul]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((div_le_iff₀ (by exact_mod_cast hn)).mpr (by simpa only [one_mul] using hp))
  have hq0 : 0 ≤ wordPower μ n X := wordPower_nonneg (by positivity) X
  exact (gaussianSmoothedGain_le hn hX iX).trans
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by norm_num))

set_option maxHeartbeats 1000000 in
/-- For a fixed gain vector, the full Gaussian source observation is bounded
by one AWGN link with squared gain equal to the sum of squared gains. -/
theorem sourceRows_info_bound {A ι : Type} [MeasurableSpace A] [Fintype ι]
    (ν : Measure A) [IsProbabilityMeasure ν] (a : EuclideanSpace ℝ (Option ι))
    {send : A → Space n} (hs : Measurable send)
    (hi : Integrable (fun m => ‖send m‖ ^ 2) ν)
    (hp : (∫ m, ‖send m‖ ^ 2 ∂ν) ≤ (n : ℝ)) (hn : 0 < n) :
    let I := info (ν.prod (receiverNoise (Option ι) n)) Prod.fst (sourceRows a send)
    I ≠ ∞ ∧ I.toReal / (n : ℝ) ≤ Real.log (1 + ‖a‖ ^ 2) / 2 := by
  obtain ⟨b, hb⟩ := exists_gain_basis a none
  let γ := stdGaussian (Space n)
  let ρ := receiverNoise ι n
  let μ := ν.prod (receiverNoise (Option ι) n)
  let κ := (ν.prod γ).prod ρ
  let T : (A × Space n) × Rows ι n → A × Rows (Option ι) n :=
    fun p => (p.1.1, joinRows (p.2, p.1.2))
  have hT : MeasurePreserving T κ μ :=
    ((MeasurePreserving.id ν).prod
      ((measurePreserving_joinRows (n := n) (ι := ι)).comp
        (Measure.measurePreserving_swap (μ := γ) (ν := ρ)))).comp (measurePreserving_prodAssoc ν γ ρ)
  let F : A × Rows (Option ι) n → A × Rows (Option ι) n :=
    Prod.map id (columns b.repr.symm)
  have hF : MeasurePreserving F μ μ :=
    (MeasurePreserving.id ν).prod (white_columns b.repr.symm)
  let V : A × Space n → Space n := fun p => ‖a‖ • send p.1 + p.2
  have hV : Measurable V := ((hs.const_smul ‖a‖).comp measurable_fst).add measurable_snd
  let R : Rows (Option ι) n → Rows (Option ι) n := columns b.repr
  have hR : Measurable R := measurable_columns _
  have hm : Measurable (sourceRows a send) := measurable_sourceRows _ hs
  have hd : info μ Prod.fst (sourceRows a send) ≤
      info μ Prod.fst (R ∘ sourceRows a send) := by
    have h := Accounting.KL.info_map_le μ measurable_fst (hR.comp hm)
      (measurable_columns (n := n) b.repr.symm)
    have he : columns b.repr.symm ∘ (R ∘ sourceRows a send) = sourceRows a send := by
      funext w
      exact congrArg ofLp ((columnsIso (n := n) b.repr).symm_apply_apply
        (toLp 2 (sourceRows a send w)))
    rwa [he] at h
  have he : (R ∘ sourceRows a send) ∘ (F ∘ T) =
      fun p => joinRows (p.2, V p.1) := by
    funext p i
    change columns b.repr
        (signalRows a (send p.1.1) + columns b.repr.symm (joinRows (p.2, p.1.2))) i = _
    rw [columns_add, columns_signalRows b hb]
    have hlin : columns b.repr (columns b.repr.symm (joinRows (p.2, p.1.2))) =
        joinRows (p.2, p.1.2) :=
      congrArg ofLp ((columnsIso (n := n) b.repr).apply_symm_apply
        (toLp 2 (joinRows (p.2, p.1.2))))
    rw [hlin]
    cases i <;> simp [joinRows, V]
  have hd' : info μ Prod.fst (sourceRows a send) ≤ info (ν.prod γ) Prod.fst V := by
    refine hd.trans ?_
    rw [← info_pullback (hF.comp hT) measurable_fst (hR.comp hm), he]
    change info κ (fun p => p.1.1) (fun p => joinRows (p.2, V p.1)) ≤ _
    have hind : IndepFun (fun p : (A × Space n) × Rows ι n => (p.1.1, V p.1))
        Prod.snd κ :=
      indepFun_prod (measurable_fst.prodMk hV) measurable_id
    rw [← info_pullback (measurePreserving_fst (μ := ν.prod γ) (ν := ρ)) measurable_fst hV]
    exact info_noise measurable_fst.fst (hV.comp measurable_fst) measurable_snd hind
      (measurable_joinRows.comp measurable_swap)
  have hl := scalar_info_bound ν hs hi hp hn ‖a‖
  exact ⟨ne_top_of_le_ne_top hl.1 hd',
    (div_le_div_of_nonneg_right (ENNReal.toReal_mono hl.1 hd') (Nat.cast_nonneg _)).trans hl.2⟩

end Networks.SourceCut
