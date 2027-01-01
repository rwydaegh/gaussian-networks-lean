import Networks.EnumNoise

/-! Exact probabilities of finite disjoint certificates for the message
and the Gaussian noise samples. No network gains enter these formulas. -/

noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι J M : Type} {n : ℕ}

theorem measurable_wordRect {s : Fin n → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    MeasurableSet {w : Space n | ∀ i, w i ∈ s i} := by
  have he : {w : Space n | ∀ i, w i ∈ s i} =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Set.univ.pi s := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable (MeasurableSet.univ_pi hs)

theorem wordRect_real {s : Fin n → Set ℝ} (hs : ∀ i, MeasurableSet (s i)) :
    (stdGaussian (Space n)).real {w : Space n | ∀ i, w i ∈ s i} =
      ∏ i, (gaussianReal 0 1).real (s i) := by
  have hmap : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) =
      stdGaussian (Space n) := map_pi_eq_stdGaussian
  have hm : Measurable (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  have he : WithLp.toLp 2 ⁻¹' {w : Space n | ∀ i, w i ∈ s i} = Set.univ.pi s := by
    ext x
    simp [Set.mem_pi]
  rw [← hmap, map_measureReal_apply hm (measurable_wordRect hs), he,
    measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem wordsRect_real [Fintype ι] {s : ι → Fin n → Set ℝ}
    (hs : ∀ i t, MeasurableSet (s i t)) :
    (Measure.pi (fun _ : ι => stdGaussian (Space n))).real
      {w : ι → Space n | ∀ i t, w i t ∈ s i t} =
      ∏ i, ∏ t, (gaussianReal 0 1).real (s i t) := by
  have he : {w : ι → Space n | ∀ i t, w i t ∈ s i t} =
      Set.univ.pi fun i => {x : Space n | ∀ t, x t ∈ s i t} := by
    ext w
    simp [Set.mem_pi]
  rw [he, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => wordRect_real (hs i)

/-- The last noise vector belongs to the sink. -/
theorem noiseRect_real [Fintype ι] {s : Option ι → Fin n → Set ℝ}
    (hs : ∀ i t, MeasurableSet (s i t)) :
    (noiseLaw ι n).real {w : Noise ι n | ∀ i t, i.elim w.2 w.1 t ∈ s i t} =
      ∏ i, ∏ t, (gaussianReal 0 1).real (s i t) := by
  have he : {w : Noise ι n | ∀ i t, i.elim w.2 w.1 t ∈ s i t} =
      {w : ι → Space n | ∀ i t, w i t ∈ s (some i) t} ×ˢ
        {x : Space n | ∀ t, x t ∈ s none t} := by
    ext w
    simp [Option.forall, and_comm]
  rw [he, noiseLaw, measureReal_prod_prod, Fintype.prod_option, mul_comm,
    wordsRect_real (fun i => hs (some i)), wordRect_real (hs none)]

theorem uniform_singleton_real [Fintype M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (a : M) :
    (Letters.Fano.uniform M).real {a} = (Fintype.card M : ℝ)⁻¹ := by
  rw [measureReal_def, Letters.Fano.uniform, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem sampleRect_real [Fintype ι] (c : RelayCode ι n) (a : c.M)
    {s : Option ι → Fin n → Set ℝ} (hs : ∀ i t, MeasurableSet (s i t)) :
    c.law.real {w : c.Sample | w.1.1 = a ∧ ∀ i t, i.elim w.2 w.1.2 t ∈ s i t} =
      (∏ i, ∏ t, (gaussianReal 0 1).real (s i t)) / Fintype.card c.M := by
  have he : {w : c.Sample | w.1.1 = a ∧ ∀ i t, i.elim w.2 w.1.2 t ∈ s i t} =
      MeasurableEquiv.prodAssoc ⁻¹' ({a} ×ˢ
        {z : Noise ι n | ∀ i t, i.elim z.2 z.1 t ∈ s i t}) := rfl
  have hmap : c.law.map MeasurableEquiv.prodAssoc =
      (Letters.Fano.uniform c.M).prod (noiseLaw ι n) := Measure.prodAssoc_prod
  rw [he, measureReal_def, ← MeasurableEquiv.map_apply, hmap]
  change ((Letters.Fano.uniform c.M).prod (noiseLaw ι n)).real
    ({a} ×ˢ {z : Noise ι n | ∀ i t, i.elim z.2 z.1 t ∈ s i t}) = _
  rw [measureReal_prod_prod, uniform_singleton_real, noiseRect_real hs, div_eq_mul_inv,
    mul_comm]

end Networks.Enum
