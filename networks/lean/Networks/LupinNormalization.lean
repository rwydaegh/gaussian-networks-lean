import Networks.CoreScore
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
Physical units for the finite Gaussian comparison. The input scalings and
receiver noise scales reproduce the coefficients of the unit-power channel.
-/

noncomputable section

namespace Networks.CoreScore.LupinNormalization

open MeasureTheory ProbabilityTheory Letters Letters.Channel Letters.Smoothed
open scoped ENNReal Classical

variable {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
  (G : Layout I J T) {n : ℕ}

abbrev index (i : Sender J T) : Vertex J T × Bool :=
  (Fintype.equivFin (Vertex J T × Bool)).symm i

omit [Fintype J] [Fintype T] [LinearOrder T] in
/-- The standard deviation of the physical noise at a receiver. -/
def noiseScale (l : Links) (i : Vertex J T × Bool) : ℚ :=
  if i.2 then 1 else l.noise

omit [Fintype J] [Fintype T] [LinearOrder T] in
/-- From unit-power words to the two physical words in a pair. -/
def inputScale (l : Links) (a b : Split) (i : Vertex J T × Bool) : ℚ :=
  if i.2 then (split a b i.1).t else l.noise * (split a b i.1).s

omit [Fintype J] [Fintype T] [LinearOrder T] in
theorem noiseScale_pos (l : Links) (i : Vertex J T × Bool) : 0 < noiseScale l i := by
  rcases i with ⟨i, _ | _⟩
  · exact l.noise_pos
  · exact zero_lt_one

omit [Fintype J] [Fintype T] [LinearOrder T] in
theorem inputScale_pos (l : Links) (a b : Split) (i : Vertex J T × Bool) :
    0 < inputScale l a b i := by
  rcases i with ⟨i, _ | _⟩
  · exact mul_pos l.noise_pos (split a b i).pos_s
  · exact (split a b i).pos_t

/-- Raw physical gains, with the edge attenuation on distinct first users. -/
def physicalGain (l : Links) (i j : Vertex J T × Bool) : ℚ :=
  match i.2, j.2 with
  | false, false =>
    if i.1 = j.1 then 1
    else if (j.1, i.1) ∈ Expansion.edges G.p G.edges then l.weak * l.edge else 0
  | false, true => if i.1 = j.1 then l.weak else 0
  | true, false => if i.1 = j.1 then 1 else 0
  | true, true => if i.1 = j.1 then 1 else 0

theorem physicalGain_mul_inputScale (l : Links) (a b : Split) (i j : Vertex J T × Bool) :
    physicalGain G l i j * inputScale l a b j =
      noiseScale l i * coefficient G l a b i j := by
  classical
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · by_cases h : i = j
    · simp [physicalGain, inputScale, noiseScale, coefficient, h]
    · by_cases he : (j,i) ∈ Expansion.edges G.p G.edges
      · simp [physicalGain, inputScale, noiseScale, coefficient, h, he]
        ring
      · simp [physicalGain, inputScale, noiseScale, coefficient, h, he]
  · by_cases h : i = j
    · simp [physicalGain, inputScale, noiseScale, coefficient, h]
      field_simp [l.noise_pos.ne']
    · simp [physicalGain, inputScale, noiseScale, coefficient, h]
  · by_cases h : i = j <;> simp [physicalGain, inputScale, noiseScale, coefficient, h]
  · by_cases h : i = j <;> simp [physicalGain, inputScale, noiseScale, coefficient, h]

omit [LinearOrder T] in
def physicalWords (l : Links) (a b : Split) (x : Sender J T → Space n) : Sender J T → Space n :=
  fun i => (inputScale l a b (index i) : ℝ) • x i

omit [LinearOrder T] in
theorem measurable_physicalWords (l : Links) (a b : Split) :
    Measurable (physicalWords (J := J) (T := T) (n := n) l a b) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply i).const_smul (inputScale l a b (index i) : ℝ)

def physicalSignal (l : Links) (x : Sender J T → Space n) (i : Sender J T) : Space n :=
  ∑ j : Sender J T, (physicalGain G l (index i) (index j) : ℝ) • x j

def physicalInterference (l : Links) (x : Sender J T → Space n) (i : Sender J T) : Space n :=
  physicalSignal G l x i - (physicalGain G l (index i) (index i) : ℝ) • x i

theorem physicalSignal_eq (l : Links) (a b : Split) (x : Sender J T → Space n) (i : Sender J T) :
    physicalSignal G l (physicalWords l a b x) i =
      (noiseScale l (index i) : ℝ) • (channel G l a b).signal x i := by
  unfold physicalSignal ScalarIC.signal
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [physicalWords, smul_smul, ← Rat.cast_mul]
  rw [physicalGain_mul_inputScale]
  rfl

theorem physicalInterference_eq (l : Links) (a b : Split) (x : Sender J T → Space n)
    (i : Sender J T) :
    physicalInterference G l (physicalWords l a b x) i =
      (noiseScale l (index i) : ℝ) • (channel G l a b).interference x i := by
  rw [physicalInterference, physicalSignal_eq, ScalarIC.interference, smul_sub]
  simp only [physicalWords, smul_smul, ← Rat.cast_mul]
  rw [physicalGain_mul_inputScale]
  rfl

omit [Fintype J] [Fintype T] [LinearOrder T] in
/-- Energy per use of the first word is bounded by r·s² and of the second by 1−s². -/
def physicalBudget (l : Links) (a b : Split) (i : Vertex J T × Bool) : ℝ :=
  if i.2 then 1 - ((split a b i.1).a : ℝ) else (l.noise : ℝ)^2 * ((split a b i.1).a : ℝ)

omit [Fintype J] [Fintype T] [LinearOrder T] in
theorem inputScale_sq (l : Links) (a b : Split) (i : Vertex J T × Bool) :
    (inputScale l a b i : ℝ)^2 = physicalBudget l a b i := by
  rcases i with ⟨i, _ | _⟩
  · simp [inputScale, physicalBudget, Split.a, mul_pow]
  · let p := split a b i
    have hc : (p.s : ℝ)^2 + (p.t : ℝ)^2 = 1 := by exact_mod_cast p.circle
    simp [inputScale, physicalBudget, Split.a]
    linarith only [hc]

theorem physical_average (l : Links) (a b : Split) (ν : Measure (Sender J T → Space n))
    (h : (channel G l a b).average ν (fun _ => id)) (i : Sender J T) :
    Integrable (fun x => ‖x i‖ ^ 2) (ν.map (physicalWords l a b)) ∧
      (∫ x, ‖x i‖ ^ 2 ∂ν.map (physicalWords l a b)) ≤
        (n : ℝ) * physicalBudget l a b (index i) := by
  have hm := measurable_physicalWords (J := J) (T := T) (n := n) l a b
  have hi : Measurable (fun x : Sender J T → Space n => ‖x i‖ ^ 2) :=
    (measurable_pi_apply i).norm.pow_const _
  have he (x : Sender J T → Space n) :
      ‖physicalWords l a b x i‖ ^ 2 = physicalBudget l a b (index i) * ‖x i‖ ^ 2 := by
    rw [physicalWords, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inputScale_sq]
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun x => ‖physicalWords l a b x i‖ ^ 2) ν
    simp_rw [he]
    exact (h i).1.const_mul (physicalBudget l a b (index i))
  · rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
    simp_rw [he, integral_const_mul]
    rw [mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa [channel, ScalarIC.unit] using (h i).2)
      (by rw [← inputScale_sq]; exact sq_nonneg _)

/-- Invertible scalar rescaling of each separate input preserves total correlation. -/
theorem totalCorrelation_scaleWords {ι : Type} [Fintype ι] (s : ι → ℝ)
    (hs : ∀ i, s i ≠ 0) (ν : Measure (ι → Space n)) [IsProbabilityMeasure ν] :
    ScalarIC.totalCorrelation (ν.map (fun x i => s i • x i)) = ScalarIC.totalCorrelation ν := by
  let f (i : ι) (x : Space n) := s i • x
  let g (i : ι) (x : Space n) := (s i)⁻¹ • x
  have hf (i : ι) : Measurable (f i) := measurable_id.const_smul (s i)
  have hg (i : ι) : Measurable (g i) := measurable_id.const_smul (s i)⁻¹
  have hm := ScalarIC.measurable_words hf
  have : IsProbabilityMeasure (ν.map (ScalarIC.words f)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : ScalarIC.words g ∘ ScalarIC.words f = id := by
    funext x i
    simp [ScalarIC.words, f, g, smul_smul, hs i]
  refine le_antisymm (ScalarIC.totalCorrelation_map_words ν hf) ?_
  have h := ScalarIC.totalCorrelation_map_words (ν.map (ScalarIC.words f)) hg
  rw [Measure.map_map (ScalarIC.measurable_words hg) hm, he, Measure.map_id] at h
  exact h

omit [LinearOrder T] in
theorem totalCorrelation_physicalWords (l : Links) (a b : Split)
    (ν : Measure (Sender J T → Space n)) [IsProbabilityMeasure ν] :
    ScalarIC.totalCorrelation (ν.map (physicalWords l a b)) = ScalarIC.totalCorrelation ν :=
  totalCorrelation_scaleWords (fun i => (inputScale l a b (index i) : ℝ))
    (fun i => by exact_mod_cast (inputScale_pos l a b (index i)).ne') ν

omit [LinearOrder T] in
theorem finite_physicalWords (l : Links) (a b : Split) (ν : Measure (Sender J T → Space n))
    (h : ∃ s : Set (Sender J T → Space n), s.Finite ∧ ∀ᵐ w ∂ν, w ∈ s) :
    ∃ s : Set (Sender J T → Space n), s.Finite ∧ ∀ᵐ w ∂ν.map (physicalWords l a b), w ∈ s := by
  obtain ⟨s, hs, hν⟩ := h
  have hf := hs.image (physicalWords l a b)
  refine ⟨_, hf, (ae_map_iff (measurable_physicalWords l a b).aemeasurable hf.measurableSet).mpr ?_⟩
  exact hν.mono fun x hx => ⟨x, hx, rfl⟩

section NoiseEntropy

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → Space n)

/-- Density of a shift plus independent Gaussian noise of standard deviation s. -/
def noiseDensity (s : ℝ) (y : Space n) : ℝ :=
  density ν (fun x => s⁻¹ • X x) (s⁻¹ • y) / s ^ n

/-- Differential entropy in the original receiver units. -/
def noiseEntropy (s : ℝ) : ℝ :=
  ∫ y, noiseDensity ν X s y * -Real.log (noiseDensity ν X s y)

private theorem map_withDensity_scale {s : ℝ} (hs : 0 < s) {d : Space n → ℝ≥0∞}
    (hd : Measurable d) :
    ((volume : Measure (Space n)).withDensity d).map (fun x => s • x) =
      ((volume : Measure (Space n)).map (fun x => s • x)).withDensity (fun x => d (s⁻¹ • x)) := by
  have hf : Measurable (fun x : Space n => s • x) := measurable_id.const_smul s
  have hg : Measurable (fun x : Space n => s⁻¹ • x) := measurable_id.const_smul s⁻¹
  ext A hA
  have hm : Measurable (fun x : Space n => d (s⁻¹ • x)) := hd.comp hg
  rw [Measure.map_apply hf hA, withDensity_apply _ (hA.preimage hf), withDensity_apply _ hA,
    setLIntegral_map hA hm hf]
  simp only [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

variable [IsProbabilityMeasure ν] {X}

theorem noiseObservation_law {s : ℝ} (hs : 0 < s) (hX : Measurable X) :
    (ν.prod (stdGaussian (Space n))).map (fun w : Ω × Space n => X w.1 + s • w.2) =
      volume.withDensity (fun y => ENNReal.ofReal (noiseDensity ν X s y)) := by
  let X₀ := fun w => s⁻¹ • X w
  have h₀ : Measurable X₀ := hX.const_smul s⁻¹
  let f := fun y : Space n => s • y
  have hf : Measurable f := measurable_id.const_smul s
  have hg : Measurable (fun x : Space n => s⁻¹ • x) := measurable_id.const_smul s⁻¹
  have he : (fun w : Ω × Space n => X w.1 + s • w.2) =
      f ∘ (fun w : Ω × Space n => X₀ w.1 + w.2) := by
    funext w
    simp [f, X₀, smul_add, smul_smul, hs.ne']
  have hobs : Measurable (fun w : Ω × Space n => X₀ w.1 + w.2) :=
    (h₀.comp measurable_fst).add measurable_snd
  rw [he, ← Measure.map_map hf hobs, observation_law h₀]
  change ((volume : Measure (Space n)).withDensity _).map (fun y => s • y) = _
  rw [map_withDensity_scale hs (measurable_density h₀).ennreal_ofReal,
    Measure.map_addHaar_smul volume hs.ne']
  simp only [Space, finrank_euclideanSpace_fin, abs_of_nonneg (by positivity : 0 ≤ (s^n)⁻¹)]
  have hd : Measurable (fun x : Space n => ENNReal.ofReal (density ν X₀ (s⁻¹ • x))) :=
    ((measurable_density h₀).comp hg).ennreal_ofReal
  rw [withDensity_smul_measure, ← withDensity_smul _ hd]
  congr 1
  funext y
  rw [noiseDensity, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  rfl

private theorem density_integral_one (hX : Measurable X) : (∫ y, density ν X y) = 1 := by
  have hm : Measurable (fun w : Ω × Space n => X w.1 + w.2) :=
    (hX.comp measurable_fst).add measurable_snd
  have he : (∫ _ : Ω × Space n, (1 : ℝ) ∂ν.prod (stdGaussian (Space n))) = 1 := by simp
  rw [← integral_map hm.aemeasurable (show Measurable (fun _ : Space n => (1 : ℝ)) from
    measurable_const).aestronglyMeasurable, observation_law hX,
    integral_withDensity_eq_integral_toReal_smul (measurable_density hX).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (density_pos hX _).le, mul_one] using he

/-- Scaling both the shift and the Gaussian noise adds the log Jacobian. -/
theorem noiseEntropy_scale {s : ℝ} (hs : 0 < s) (hX : Measurable X)
    (hi : Integrable (fun x => ‖X x‖ ^ 2) ν) :
    noiseEntropy ν (fun x => s • X x) s = Real.log (s ^ n) + entropy ν X := by
  let d := density ν X
  let c := Real.log (s ^ n)
  let f := fun y => d y * c + d y * -Real.log (d y)
  have he (y : Space n) : noiseDensity ν (fun x => s • X x) s y = d (s⁻¹ • y) / s ^ n := by
    simp [noiseDensity, smul_smul, hs.ne', d]
  have h (y : Space n) :
      noiseDensity ν (fun x => s • X x) s y * -Real.log (noiseDensity ν (fun x => s • X x) s y) =
        f (s⁻¹ • y) / s ^ n := by
    rw [he, Real.log_div (density_pos hX _).ne' (pow_pos hs _).ne']
    unfold f c
    ring
  unfold noiseEntropy
  simp_rw [h]
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, smul_eq_mul,
    finrank_euclideanSpace_fin, mul_div_cancel_left₀ _ (pow_pos hs _).ne']
  have hn : (∫ y, d y) = 1 := density_integral_one ν hX
  unfold f entropy
  rw [integral_add ((integrable_of_integral_eq_one hn).mul_const c) (integrable_entropy hX hi),
    integral_mul_const, hn, one_mul]

omit [IsProbabilityMeasure ν] in
private theorem noiseEntropy_map {Y : Type*} [MeasurableSpace Y]
    {g : Ω → Y} {V : Y → Space n} (hg : Measurable g) (hV : Measurable V) (s : ℝ) :
    noiseEntropy (ν.map g) V s = noiseEntropy ν (V ∘ g) s := by
  have h (y : Space n) : noiseDensity (ν.map g) V s y = noiseDensity ν (V ∘ g) s y := by
    have hm : Measurable (fun z => GaussianList.pdf 1 (s⁻¹ • y - s⁻¹ • V z)) :=
      (GaussianList.continuous_pdf 1).measurable.comp (measurable_const.sub (hV.const_smul s⁻¹))
    unfold noiseDensity density
    rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
    rfl
  simp only [noiseEntropy, h]

end NoiseEntropy

/-- Difference of the two physical entropy terms for one receiver. -/
def physicalScore (l : Links) (ν : Measure (Sender J T → Space n)) (i : Sender J T) : ℝ :=
  noiseEntropy ν (fun x => physicalSignal G l x i) (noiseScale l (index i) : ℝ) -
    noiseEntropy ν (fun x => physicalInterference G l x i) (noiseScale l (index i) : ℝ)

/-- Coordinatewise second moments give second moments for both receiver shifts. -/
theorem signal_energy {ι : Type} [Fintype ι] (H : ScalarIC ι)
    (ν : Measure (ι → Space n)) (h : ∀ j, Integrable (fun x => ‖x j‖ ^ 2) ν) (i : ι) :
    Integrable (fun x => ‖H.signal x i‖ ^ 2) ν ∧
      Integrable (fun x => ‖H.interference x i‖ ^ 2) ν := by
  let f (j : ι) (x : ι → Space n) := (H.gain i j : ℝ) • x j
  have hf (j : ι) : MemLp (f j) 2 ν := by
    have hm : Measurable (fun x : ι → Space n => x j) := measurable_pi_apply j
    exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (h j)).const_smul
      (H.gain i j : ℝ)
  have hs : MemLp (fun x => H.signal x i) 2 ν :=
    memLp_finsetSum (f := f) Finset.univ (fun j _ => hf j)
  have ht : MemLp (fun x => H.interference x i) 2 ν := hs.sub (hf i)
  exact ⟨(memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs,
    (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht⟩

/-- The two Jacobian terms cancel for each physical receiver. -/
theorem physicalScore_eq (l : Links) (a b : Split) (ν : Measure (Sender J T → Space n))
    [IsProbabilityMeasure ν] (h : (channel G l a b).average ν (fun _ => id)) (i : Sender J T) :
    physicalScore G l (ν.map (physicalWords l a b)) i = (channel G l a b).score ν i := by
  let H := channel G l a b
  let s := (noiseScale l (index i) : ℝ)
  have hs : 0 < s := by
    change (0 : ℝ) < (noiseScale l (index i) : ℝ)
    exact_mod_cast noiseScale_pos l (index i)
  have hS : Measurable (fun x : Sender J T → Space n => physicalSignal G l x i) := by
    unfold physicalSignal
    fun_prop
  have hI : Measurable (fun x : Sender J T → Space n => physicalInterference G l x i) :=
    hS.sub (by fun_prop)
  have hm := measurable_physicalWords (J := J) (T := T) (n := n) l a b
  obtain ⟨hS', hI'⟩ := signal_energy H ν (fun j => (h j).1) i
  have hS_eq : (fun x : Sender J T → Space n => physicalSignal G l x i) ∘ physicalWords l a b =
      fun x => s • H.signal x i := funext (fun x => physicalSignal_eq G l a b x i)
  have hI_eq : (fun x : Sender J T → Space n => physicalInterference G l x i) ∘ physicalWords l a b =
      fun x => s • H.interference x i := funext (fun x => physicalInterference_eq G l a b x i)
  rw [physicalScore, noiseEntropy_map ν hm hS, noiseEntropy_map ν hm hI, hS_eq, hI_eq,
    noiseEntropy_scale ν hs (H.measurable_signal i) hS',
    noiseEntropy_scale ν hs (H.measurable_interference i) hI', ScalarIC.score]
  change Real.log (s ^ n) + entropy ν (fun x => H.signal x i) -
    (Real.log (s ^ n) + entropy ν (fun x => H.interference x i)) = _
  ring

end Networks.CoreScore.LupinNormalization
