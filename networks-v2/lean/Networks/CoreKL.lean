import Networks.CoreModel

/-!
The scalar interference converse with statistically dependent labels.
Removing a known waveform from the intended output costs at most the total
correlation of the labels. Consequently an entropy estimate on the transmitted
word law suffices for arbitrary standard Borel labels.
-/

noncomputable section

namespace Networks.ScalarIC

open Letters Letters.Channel Letters.Smoothed MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] {n : ℕ} (H : Networks.ScalarIC ι)

/-- The noiseless part of the output after removing the intended word. -/
def interference (x : ι → Space n) (i : ι) : Space n :=
  H.signal x i - (H.gain i i : ℝ) • x i

theorem measurable_signal (i : ι) : Measurable (fun x : ι → Space n => H.signal x i) := by
  unfold signal
  fun_prop

theorem measurable_interference (i : ι) :
    Measurable (fun x : ι → Space n => H.interference x i) :=
  (H.measurable_signal i).sub (by fun_prop)

/-- The desired output entropy minus the entropy of interference and noise.
Both terms are ordinary differential entropies after unit Gaussian smoothing. -/
def score (ν : Measure (ι → Space n)) (i : ι) : ℝ :=
  entropy ν (fun x => H.signal x i) - entropy ν (fun x => H.interference x i)

/-- The input to the label argument. This bound only concerns the joint
law of the transmitted words. K is in ordinary nats, as are both entropies. -/
def EntropyPrice (C K : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ K ∧
  ∀ {n : ℕ}, 0 < n → ∀ (ν : Measure (ι → Space n)) [IsProbabilityMeasure ν],
    H.average ν (fun _ => id) → totalCorrelation ν ≠ ∞ →
    ∑ i, H.score ν i ≤ n * C + K * (totalCorrelation ν).toReal

section Labels

variable {L : ι → Type} [∀ i, MeasurableSpace (L i)]
  (μ : Measure ((i : ι) → L i)) [IsProbabilityMeasure μ]
  {X : (i : ι) → L i → Space n}

def words (X : (i : ι) → L i → Space n) (w : (i : ι) → L i) : ι → Space n :=
  fun i => X i (w i)

omit [Fintype ι] in
theorem measurable_words (hX : ∀ i, Measurable (X i)) : Measurable (words X) :=
  Measurable.of_eval fun i => (hX i).comp (measurable_pi_apply i)

/-- Local encoding cannot increase total correlation. -/
theorem totalCorrelation_map_words (hX : ∀ i, Measurable (X i)) :
    totalCorrelation (μ.map (words X)) ≤ totalCorrelation μ := by
  let ν := fun i => μ.map (Function.eval i)
  have hp (i : ι) : IsProbabilityMeasure (ν i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have he (i : ι) : (μ.map (words X)).map (Function.eval i) = (ν i).map (X i) := by
    unfold ν
    rw [Measure.map_map (measurable_pi_apply i) (measurable_words hX),
      Measure.map_map (hX i) (measurable_pi_apply i)]
    rfl
  have hm : (Measure.pi ν).map (words X) = Measure.pi (fun i => (ν i).map (X i)) :=
    Measure.pi_map_pi (fun i => (hX i).aemeasurable)
  have hd := klDiv_map_le μ (Measure.pi ν) (measurable_words hX)
  rw [hm] at hd
  simp only [totalCorrelation, he]
  exact hd

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem average_map_words (hX : ∀ i, Measurable (X i)) (hp : H.average μ X) :
    H.average (μ.map (words X)) (fun _ => id) := by
  intro i
  have hm : Measurable (fun x : ι → Space n => ‖x i‖ ^ 2) := (measurable_pi_apply i).norm.pow_const _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable
    (measurable_words hX).aemeasurable).mpr (hp i).1, ?_⟩
  change (∫ x, ‖x i‖ ^ 2 ∂μ.map (words X)) ≤ _
  rw [integral_map (measurable_words hX).aemeasurable hm.aestronglyMeasurable]
  exact (hp i).2

private theorem interference_independent (ν : (i : ι) → Measure (L i))
    [∀ i, IsProbabilityMeasure (ν i)] (hX : ∀ i, Measurable (X i)) (i : ι) :
    IndepFun (fun w => H.interference (words X w) i) (Function.eval i) (Measure.pi ν) := by
  classical
  let s := Finset.univ.erase i
  have hi : iIndepFun (fun j => (Function.eval j : ((a : ι) → L a) → L j)) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs := hi.indepFun_finset s {i} (by simp [s]) (fun j => measurable_pi_apply j)
  let f := fun w : (j : ↥s) → L j => ∑ j : ↥s, (H.gain i j : ℝ) • X j (w j)
  have hf : Measurable f :=
    by unfold f; fun_prop
  have hx : (fun w => H.interference (words X w) i) =
      f ∘ (fun w (j : ↥s) => w j) := by
    funext w
    simp only [f, Function.comp_apply, interference, signal, words]
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact (Finset.sum_attach s (fun j => (H.gain i j : ℝ) • X j (w j))).symm
  rw [hx]
  exact hs.comp hf (measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset ι)))

variable [∀ i, StandardBorelSpace (L i)]

/-- Testing the label against the sum of all *other* waveforms costs at most
the total correlation. Under the product reference these terms are independent.
The entropy chain rule drops the change in the law of the interference itself. -/
theorem interference_info_le (hX : ∀ i, Measurable (X i)) (i : ι) :
    ScoreTest.info μ (Function.eval i) (fun w => H.interference (words X w) i) ≤
      totalCorrelation μ := by
  let V := fun w => H.interference (words X w) i
  have hV : Measurable V := (H.measurable_interference i).comp (measurable_words hX)
  let A := (Function.eval i : ((j : ι) → L j) → L i)
  have hA : Measurable A := measurable_pi_apply i
  have : Nonempty (L i) := Nonempty.map A (nonempty_of_isProbabilityMeasure μ)
  let ν := fun j => μ.map (Function.eval j)
  have hp (j : ι) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).mpr inferInstance
  let P := Measure.pi ν
  have ha : P.map A = μ.map A := (measurePreserving_eval ν i).map_eq
  have hi : IndepFun V A P := H.interference_independent ν hX i
  have hd := klDiv_map_le μ P (hV.prodMk hA)
  rw [hi.map_prod_eq_prod_map_map hV.aemeasurable hA.aemeasurable, ha] at hd
  have : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hc := klDiv_compProd_eq_add (μ.map V) (P.map V) (condDistrib A V μ)
    (Kernel.const (Space n) (μ.map A))
  rw [compProd_map_condDistrib hV.aemeasurable hA.aemeasurable, Measure.compProd_const,
    Measure.compProd_const] at hc
  rw [hc] at hd
  rw [ScoreTest.info_comm hA hV]
  exact le_trans le_add_self hd

end Labels

section NoisyInfo

variable {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → T} {V : Ω → Space n}

omit [Fintype ι] in
private theorem noisy_info_le (hA : Measurable A) (hV : Measurable V) :
    ScoreTest.info (P.prod (stdGaussian (Space n))) (A ∘ Prod.fst) (fun w => V w.1 + w.2)
      ≤ ScoreTest.info P A V := by
  let G := stdGaussian (Space n)
  have hi : IndepFun (fun w : Ω × Space n => (A w.1, V w.1)) Prod.snd (P.prod G) :=
    indepFun_prod (X := fun w => (A w, V w)) (Y := id) (hA.prodMk hV) measurable_id
  have hd := ScoreTest.info_noise (μ := P.prod G) (hA.comp measurable_fst)
    (hV.comp measurable_fst) measurable_snd hi
    (w := fun z : Space n × Space n => z.1 + z.2) (by fun_prop)
  refine hd.trans_eq ?_
  unfold ScoreTest.info
  have he : (P.prod G).map Prod.fst = P := measurePreserving_fst.map_eq
  change klDiv ((P.prod G).map ((fun w => (A w,V w)) ∘ Prod.fst)) _ = _
  rw [← Measure.map_map (hA.prodMk hV) measurable_fst,
    ← Measure.map_map hA measurable_fst, ← Measure.map_map hV measurable_fst, he]

omit [Fintype ι] in
private theorem info_smoothing (hA : Measurable A) (hV : Measurable V) (hp : MemLp V 2 P) :
    let I := ScoreTest.info (P.prod (stdGaussian (Space n)))
      (A ∘ Prod.fst) (fun w => V w.1 + w.2)
    I ≠ ∞ ∧ I.toReal = entropy P V - entropyGiven P A V := by
  have hi := labelled_klDiv hA hV ((memLp_two_iff_integrable_sq_norm
    hV.aestronglyMeasurable).mp hp)
  have he : (P.prod (stdGaussian (Space n))).map (A ∘ Prod.fst) = P.map A := by
    rw [← Measure.map_map hA measurable_fst, measurePreserving_fst.map_eq]
  dsimp only [ScoreTest.info]
  rw [he]
  exact hi

omit [Fintype ι] [IsProbabilityMeasure P] in
private theorem entropy_map_eq {Y : Type} [MeasurableSpace Y]
    {g : Ω → Y} {f : Y → Space n} (hg : Measurable g) (hf : Measurable f) :
    entropy (P.map g) f = entropy P (f ∘ g) := by
  unfold entropy
  rw [← GaussianChannel.density_map (P.map g) hf, Measure.map_map hf hg,
    GaussianChannel.density_map P (hf.comp hg)]

end NoisyInfo

variable {L : ι → Type} [∀ i, MeasurableSpace (L i)] [∀ i, StandardBorelSpace (L i)]
  (μ : Measure ((i : ι) → L i)) [IsProbabilityMeasure μ]
  {X : (i : ι) → L i → Space n}

omit [∀ i, StandardBorelSpace (L i)] [IsProbabilityMeasure μ] in
private theorem signal_energy (hX : ∀ i, Measurable (X i)) (hp : H.average μ X) (i : ι) :
    MemLp ((fun x => H.signal x i) ∘ words X) 2 μ ∧
    MemLp ((fun x => H.interference x i) ∘ words X) 2 μ := by
  let x := fun j (w : (j : ι) → L j) => X j (w j)
  have hx (j : ι) : MemLp (x j) 2 μ := by
    have hm : Measurable (x j) := (hX j).comp (measurable_pi_apply j)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (hp j).1
  let f := fun j => (H.gain i j : ℝ) • x j
  have hf (j : ι) : MemLp (f j) 2 μ := (hx j).const_smul (H.gain i j : ℝ)
  have hy := memLp_finsetSum (f := f) Finset.univ (fun j _ => hf j)
  exact ⟨hy,hy.sub (hf i)⟩

omit [∀ i, StandardBorelSpace (L i)] [IsProbabilityMeasure μ] in
private theorem info_eq (hX : ∀ i, Measurable (X i)) (i : ι) :
    H.info μ X i = ScoreTest.info (μ.prod (stdGaussian (Space n)))
       ((Function.eval i) ∘ Prod.fst) (fun w => H.signal (words X w.1) i + w.2) := by
  let A := (Function.eval i : ((j : ι) → L j) → L i)
  let Y := (fun x : ι → Space n => H.signal x i) ∘ words X
  let G := stdGaussian (Space n)
  have hA : Measurable A := measurable_pi_apply i
  have hY : Measurable Y := (H.measurable_signal i).comp (measurable_words hX)
  let f := fun w : ((j : ι) → L j) × Space n => (A w.1, Y w.1 + w.2)
  have hm : Measurable f := (hA.comp measurable_fst).prodMk ((hY.comp measurable_fst).add measurable_snd)
  change klDiv ((μ.prod G).map f) (((μ.prod G).map f).fst.prod ((μ.prod G).map f).snd) = _
  rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
  rfl

omit [∀ i, StandardBorelSpace (L i)] in
private theorem cond_eq (hX : ∀ i, Measurable (X i)) (i : ι) :
    entropyGiven μ (Function.eval i) ((fun x => H.signal x i) ∘ words X) =
    entropyGiven μ (Function.eval i) ((fun x => H.interference x i) ∘ words X) := by
  let A := (Function.eval i : ((j : ι) → L j) → L i)
  let Y := (fun x : ι → Space n => H.signal x i) ∘ words X
  let V := (fun x : ι → Space n => H.interference x i) ∘ words X
  have hA : Measurable A := measurable_pi_apply i
  have hV : Measurable V := (H.measurable_interference i).comp (measurable_words hX)
  let shift := fun a => (H.gain i i : ℝ) • X i a
  have hs : Measurable shift := by unfold shift; fun_prop
  have he : Y = fun w => V w + shift (A w) := by
    funext w
    exact (sub_add_cancel (Y w) (shift (A w))).symm
  change entropyGiven μ A Y = entropyGiven μ A V
  rw [he, entropyGiven_translate hA hV hs]

/-- For each receiver the excess over the smoothed entropy difference
is the information in the noisy interference about the intended label. -/
theorem info_le_score (hX : ∀ i, Measurable (X i)) (hp : H.average μ X)
    (ht : totalCorrelation μ ≠ ∞) (i : ι) :
    H.info μ X i ≠ ∞ ∧
    (H.info μ X i).toReal ≤ H.score (μ.map (words X)) i + (totalCorrelation μ).toReal := by
  let A := (Function.eval i : ((j : ι) → L j) → L i)
  let Y := (fun x : ι → Space n => H.signal x i) ∘ words X
  let V := (fun x : ι → Space n => H.interference x i) ∘ words X
  have hA : Measurable A := measurable_pi_apply i
  have hY : Measurable Y := (H.measurable_signal i).comp (measurable_words hX)
  have hV : Measurable V := (H.measurable_interference i).comp (measurable_words hX)
  obtain ⟨hy, hv⟩ := H.signal_energy μ hX hp i
  have hi : H.info μ X i = ScoreTest.info (μ.prod (stdGaussian (Space n))) (A ∘ Prod.fst)
      (fun w => Y w.1 + w.2) := H.info_eq μ hX i
  have hcond : entropyGiven μ A Y = entropyGiven μ A V := H.cond_eq μ hX i
  have hiY := info_smoothing hA hY hy
  have hiV := info_smoothing hA hV hv
  have hd := (noisy_info_le (P := μ) hA hV).trans (H.interference_info_le μ hX i)
  have he := ENNReal.toReal_mono ht hd
  rw [hiV.2] at he
  have hs : H.score (μ.map (words X)) i = entropy μ Y - entropy μ V :=
    congrArg₂ (· - ·)
      (entropy_map_eq (P := μ) (measurable_words hX) (H.measurable_signal i))
      (entropy_map_eq (P := μ) (measurable_words hX) (H.measurable_interference i))
  rw [hi, hiY.2, hs, hcond]
  refine ⟨hiY.1, ?_⟩
  exact (sub_add_sub_cancel (entropy μ Y) (entropy μ V) (entropyGiven μ A V)).symm.le.trans
    (add_le_add_right he _)

variable {H} {C K : ℝ}

/-- The label cost increases the coefficient by one per sender. This
implication has no independence hypothesis on the transmitted words. -/
theorem EntropyPrice.dependencePrice (h : H.EntropyPrice C K) :
    H.DependencePrice C (K + Fintype.card ι) := by
  refine ⟨h.1, add_nonneg h.2.1 (Nat.cast_nonneg _), ?_⟩
  intro n hn L _ _ μ _ X hX hp
  cases isEmpty_or_nonempty ι with
  | inl hempty => simp
  | inr hne =>
  by_cases ht : totalCorrelation μ = ∞
  · have hk : 0 < K + (Fintype.card ι : ℝ) :=
      add_pos_of_nonneg_of_pos h.2.1 (by exact_mod_cast Fintype.card_pos)
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne', add_top]
    exact le_top
  have hw : IsProbabilityMeasure (μ.map (words X)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_words hX).aemeasurable).mpr inferInstance
  have hd := totalCorrelation_map_words μ hX
  have hb := h.2.2 hn (μ.map (words X)) (H.average_map_words μ hX hp) (ne_top_of_le_ne_top ht hd)
  have he := hb.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht hd) h.2.1) _)
  have hi := H.info_le_score μ hX hp ht
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hi i).2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hf : ∑ i, H.info μ X i ≠ ∞ := ENNReal.sum_ne_top.mpr (fun i _ => (hi i).1)
  have hm := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := K + Fintype.card ι)) ht
  apply (ENNReal.toReal_le_toReal hf
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hm⟩)).mp
  rw [ENNReal.toReal_sum (fun i _ => (hi i).1),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) h.1),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (add_nonneg h.2.1 (Nat.cast_nonneg _)),
    add_mul, ← add_assoc]
  exact hs.trans (add_le_add_left he _)

section Quantization

open Filter
open scoped Topology

/-- Only the law of the words has finite support. The Gaussian observations
are still continuous and the support need not have a prescribed size. -/
def FiniteEntropyPrice (H : Networks.ScalarIC ι) (C K : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ K ∧
  ∀ {n : ℕ}, 0 < n → ∀ (ν : Measure (ι → Space n)) [IsProbabilityMeasure ν],
    (∃ s : Set (ι → Space n), s.Finite ∧ ∀ᵐ w ∂ν, w ∈ s) →
    H.average ν (fun _ => id) → totalCorrelation ν ≠ ∞ →
    ∑ i, H.score ν i ≤ n * C + K * (totalCorrelation ν).toReal

private def cut (k : ℕ) (x : ι → Space n) : ι → Space n := fun i => Quantize.quantizer k (x i)

omit [Fintype ι] in
private theorem cut_measurable (k : ℕ) : Measurable (cut (ι := ι) (n := n) k) :=
  Measurable.of_eval fun i => (Quantize.quantizer k).measurable.comp (measurable_pi_apply i)

variable (ν : Measure (ι → Space n)) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem cut_finite (k : ℕ) :
    ∃ s : Set (ι → Space n), s.Finite ∧ ∀ᵐ w ∂ν.map (cut k), w ∈ s := by
  let t := fun _ : ι => Set.range (Quantize.quantizer k : Space n → Space n)
  have he : {f : ι → Space n | ∀ i, f i ∈ t i}.Finite :=
    Set.Finite.pi' (t := t) (fun _ => (Quantize.quantizer k).finite_range)
  refine ⟨_, he, (ae_map_iff (cut_measurable k).aemeasurable he.measurableSet).mpr ?_⟩
  exact ae_of_all _ fun w i => ⟨w i, rfl⟩

omit [Fintype ι] in
private theorem entropy_cut (hp : H.average ν (fun _ => id)) (s : Finset ι) (a : ι → ℝ) :
    let f := fun x : ι → Space n => ∑ j ∈ s, a j • x j
    Tendsto (fun k => entropy (ν.map (cut k)) f) atTop (𝓝 (entropy ν f)) := by
  intro f
  have hf : Measurable f := by unfold f; fun_prop
  let b := fun j (x : ι → Space n) => ‖a j‖ * ‖x j‖
  have hb (j : ι) : MemLp (b j) 2 ν := by
    have hm : Measurable (fun x : ι → Space n => x j) := measurable_pi_apply j
    have he := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (hp j).1
    exact he.norm.const_mul _
  have hsum := memLp_finsetSum (f := b) s (fun j _ => hb j)
  have hi := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
  simp_rw [entropy_map_eq (cut_measurable _) hf]
  refine tendsto_entropy hf (fun k => hf.comp (cut_measurable k)) hi ?_ ?_
  · intro k x
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖∑ j ∈ s, a j • Quantize.quantizer k (x j)‖ ≤ ‖∑ j ∈ s, b j x‖
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (Real.le_norm_self _))
    intro j _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (Quantize.norm_le k (x j)) (norm_nonneg _)
  · intro x
    exact tendsto_finsetSum s (fun j _ => (Quantize.tendsto_quantizer (x j)).const_smul (a j))

private theorem score_cut (hp : H.average ν (fun _ => id)) (i : ι) :
    Tendsto (fun k => H.score (ν.map (cut k)) i) atTop (𝓝 (H.score ν i)) := by
  classical
  have he (x : ι → Space n) : H.interference x i =
      ∑ j ∈ Finset.univ.erase i, (H.gain i j : ℝ) • x j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rfl
  simp only [score, he]
  exact (entropy_cut ν hp Finset.univ (fun j => (H.gain i j : ℝ))).sub
    (entropy_cut ν hp (Finset.univ.erase i) (fun j => (H.gain i j : ℝ)))

/-- Quantize each word separately. This preserves the power inequalities
and cannot increase the total correlation. Only smoothed entropies need to
converge, so no projections from the finite-law proof need a limit. -/
theorem FiniteEntropyPrice.entropyPrice (h : H.FiniteEntropyPrice C K) :
    H.EntropyPrice C K := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro n hn ν _ hp ht
  apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => score_cut ν hp i))
  refine Eventually.of_forall fun k => ?_
  have hw : IsProbabilityMeasure (ν.map (cut k)) :=
    (Measure.isProbabilityMeasure_map_iff (cut_measurable k).aemeasurable).mpr inferInstance
  let X := fun _ : ι => (Quantize.quantizer k : Space n → Space n)
  have hx : ∀ i, Measurable (X i) := fun _ => (Quantize.quantizer k).measurable
  have he : H.average ν X := by
    intro i
    have hm : AEMeasurable (fun x : ι → Space n => x i) ν :=
      (measurable_pi_apply i).aemeasurable
    exact ⟨Quantize.square_integrable hm (hp i).1 k,
      (Quantize.power_le hm (hp i).1 k).trans (hp i).2⟩
  have hd : totalCorrelation (ν.map (cut k)) ≤ totalCorrelation ν :=
    totalCorrelation_map_words ν hx
  have hp' : H.average (ν.map (cut k)) (fun _ => id) := H.average_map_words ν hx he
  exact (h.2.2 hn _ (cut_finite ν k) hp' (ne_top_of_le_ne_top ht hd)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ht hd) h.2.1) _)

end Quantization
end Networks.ScalarIC
