import Networks.CutCovarianceMoments
import Capacity.OutputDPI
import Letters.GaussianChannel
import Letters.LabelBalance
import Letters.ScoreTest

/-! The covariance upper bound for a single Gaussian network cut. -/

noncomputable section

namespace Networks.CutCovariance

open Letters.Channel Letters.ScoreTest Letters.Smoothed Letters.OutputDivergence
  MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m n : ℕ}

theorem entropy_le_log_det {X : Ω → Space n} (hX : Measurable X) (h₂ : MemLp X 2 μ) :
    entropy μ X - noise n ≤ Real.log (1 + covariance μ X).det / 2 := by
  let x := channelInput hX h₂
  let x₀ := x.centered
  have hc : entropy μ x₀.X = entropy μ X :=
    entropy_add_const μ X (-(∫ ω, X ω ∂μ))
  have h := (Capacity.OutputDPI.matched_divergence x₀ x.centered_mean PosDef.one).2
  rw [Capacity.OutputDPI.entropy_one] at h
  change _ = (n : ℝ) + (n : ℝ) * Real.log (2 * Real.pi) +
    Real.log (covariance μ X + 1).det - 2 * entropy μ x₀.X at h
  rw [hc, add_comm (covariance μ X)] at h
  have hnon := ENNReal.toReal_nonneg (a := klDiv (Capacity.OutputDPI.withGaussian x₀ 1)
    (multivariateGaussian 0 (Capacity.Channel.secondMoment x₀ + 1)))
  rw [noise_eq]
  linarith only [h, hnon]

/-- Revealing a measurable label decreases the entropy of an observation
with fresh Gaussian noise by exactly the mutual information. -/
theorem info_gaussian_entropies {A : Type} [MeasurableSpace A]
    {L : Ω → A} {X Z : Ω → Space n}
    (hL : Measurable L) (hX : Measurable X) (hZ : Measurable Z)
    (hz : μ.map Z = stdGaussian (Space n))
    (hind : IndepFun (fun w => (L w, X w)) Z μ) (h₂ : MemLp X 2 μ) :
    info μ L (fun w => X w + Z w) ≠ ∞ ∧
      (info μ L (fun w => X w + Z w)).toReal = entropy μ X - entropyGiven μ L X := by
  let T := fun z : (A × Space n) × Space n => (z.1.1, z.1.2 + z.2)
  have ht : Measurable T := by unfold T; fun_prop
  have hm := hind.map_prod_eq_prod_map_map (hL.prodMk hX).aemeasurable hZ.aemeasurable
  have hj : μ.map (fun w => (L w, X w + Z w)) =
      (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, X p.1 + p.2)) := by
    calc
      _ = ((μ.map (fun w => (L w, X w))).prod (μ.map Z)).map T := by
        rw [← hm, Measure.map_map ht ((hL.prodMk hX).prodMk hZ)]
        rfl
      _ = _ := by
        have hp := Measure.map_prod_map μ (stdGaussian (Space n)) (hL.prodMk hX) measurable_id
        rw [Measure.map_id] at hp
        rw [hz, hp, Measure.map_map ht ((hL.prodMk hX).prodMap measurable_id)]
        rfl
  have ho : μ.map (fun w => X w + Z w) =
      (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2) := by
    have he := congrArg Measure.snd hj
    have hu : Measurable (fun w => X w + Z w) := hX.add hZ
    have hv : Measurable (fun p : Ω × Space n => X p.1 + p.2) :=
      (hX.comp measurable_fst).add measurable_snd
    have hl : Measurable (fun p : Ω × Space n => L p.1) := hL.comp measurable_fst
    rwa [Measure.snd_map_prodMk hL hu, Measure.snd_map_prodMk hl hv] at he
  unfold info
  rw [hj, ho]
  exact labelled_klDiv hL hX
    ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp h₂)

theorem entropyGiven_known {A : Type} [MeasurableSpace A] {L : Ω → A}
    {f : A → Space n} (hL : Measurable L) (hf : Measurable f) :
    entropyGiven μ L (f ∘ L) = noise n := by
  have he := entropyGiven_translate (μ := μ) hL (measurable_const (a := (0 : Space n))) hf
  simp only [zero_add] at he
  rw [Function.comp_def, he, Letters.GaussianChannel.entropyGiven_indep hL measurable_const
    (indepFun_const_left _ _)]
  simp [noise, entropy, density]

/-- Smoothed conditional entropy depends on the joint law of its arguments. -/
theorem entropyGiven_of_map_eq {P A : Type} [MeasurableSpace P] [MeasurableSpace A]
    {F : Ω → P} {L : P → A} {X : P → Space n} {ρ : Measure P} [IsProbabilityMeasure ρ]
    (hF : Measurable F) (hL : Measurable L) (hX : Measurable X) (hmap : μ.map F = ρ) :
    entropyGiven ρ L X = entropyGiven μ (L ∘ F) (X ∘ F) := by
  have hl : ρ.map L = μ.map (L ∘ F) := by
    rw [← hmap, Measure.map_map hL hF]
  have hK : condDistrib (X ∘ F) (L ∘ F) μ =ᵐ[μ.map (L ∘ F)] condDistrib X L ρ := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hL.comp hF) (hX.comp hF)
    rw [← hl, compProd_map_condDistrib hL.aemeasurable hX.aemeasurable,
      ← hmap, Measure.map_map (hL.prodMk hX) hF]
    rfl
  unfold entropyGiven conditional
  rw [hl]
  apply integral_congr_ae
  filter_upwards [hK] with w hw
  rw [hw]

theorem entropyGiven_map {P A : Type} [MeasurableSpace P] [MeasurableSpace A]
    {F : Ω → P} {L : P → A} {X : P → Space n} [IsProbabilityMeasure (μ.map F)]
    (hF : Measurable F) (hL : Measurable L) (hX : Measurable X) :
    entropyGiven (μ.map F) L X = entropyGiven μ (L ∘ F) (X ∘ F) :=
  entropyGiven_of_map_eq hF hL hX rfl

/-- Mutual information of a vector and its additive Gaussian observation. -/
theorem info_gaussian_le {X Z : Ω → Space n} (hX : Measurable X) (hZ : Measurable Z)
    (hz : μ.map Z = stdGaussian (Space n)) (hind : IndepFun X Z μ) (h₂ : MemLp X 2 μ) :
    info μ X (fun w => X w + Z w) ≠ ∞ ∧
      (info μ X (fun w => X w + Z w)).toReal ≤ Real.log (1 + covariance μ X).det / 2 := by
  have h := info_gaussian_entropies hX hX hZ hz
    (hind.comp (measurable_id.prodMk measurable_id) measurable_id) h₂
  have hk : entropyGiven μ X (id ∘ X) = noise n :=
    entropyGiven_known (μ := μ) (L := X) (f := id) hX measurable_id
  change entropyGiven μ X X = noise n at hk
  rw [hk] at h
  exact ⟨h.1, h.2.le.trans (entropy_le_log_det hX h₂)⟩

variable {A : Type} [MeasurableSpace A]
variable {X : Ω → Space m} {U : Ω → A} {f : A → Space n} {Z : Ω → Space n}

set_option maxHeartbeats 800000 in
/-- Conditional information across a rectangular channel. A shift determined
by the conditioning inputs cancels, even when those inputs depend on the
transmitting inputs. -/
theorem conditionalInfo_gaussian_eq (B : Matrix (Fin n) (Fin m) ℝ)
    (hX : Measurable X) (hU : Measurable U) (hf : Measurable f) (hZ : Measurable Z)
    (hz : μ.map Z = stdGaussian (Space n)) (hind : IndepFun (fun w => (X w, U w)) Z μ)
    (h₂ : MemLp X 2 μ) (h₂shift : MemLp (f ∘ U) 2 μ) :
    let Y := fun w => B.toEuclideanLin (X w) + f (U w) + Z w
    conditionalInfo μ X Y U ≠ ∞ ∧
      (conditionalInfo μ X Y U).toReal =
        entropyGiven μ U (fun w => B.toEuclideanLin (X w)) - noise n := by
  let g : A × Space m → Space n := fun p => B.toEuclideanLin p.2 + f p.1
  let V := fun w => B.toEuclideanLin (X w)
  let T := fun w => V w + f (U w)
  let Y := fun w => T w + Z w
  change conditionalInfo μ X Y U ≠ ∞ ∧
    (conditionalInfo μ X Y U).toReal = entropyGiven μ U V - noise n
  have hlin : Measurable (B.toEuclideanLin : Space m → Space n) :=
    B.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hV : Measurable V := hlin.comp hX
  have hg : Measurable g := (hlin.comp measurable_snd).add (hf.comp measurable_fst)
  have hT : Measurable T := hV.add (hf.comp hU)
  have hY : Measurable Y := hT.add hZ
  have hTV : MemLp T 2 μ :=
    (h₂.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap).add h₂shift
  let L : Ω → A × Space m := fun w => (U w, X w)
  have hL : Measurable L := hU.prodMk hX
  let F : Space m × A → Space n := fun p => B.toEuclideanLin p.1 + f p.2
  have hF : Measurable F := (hlin.comp measurable_fst).add (hf.comp measurable_snd)
  have hIndU : IndepFun (fun w => (U w, T w)) Z μ :=
    hind.comp (measurable_snd.prodMk hF) measurable_id
  have hIndL : IndepFun (fun w => (L w, T w)) Z μ :=
    hind.comp (measurable_swap.prodMk hF) measurable_id
  obtain ⟨_, h1⟩ := info_gaussian_entropies hU hT hZ hz hIndU hTV
  obtain ⟨hFin, h2⟩ := info_gaussian_entropies hL hT hZ hz hIndL hTV
  change info μ L Y ≠ ∞ at hFin
  change (info μ U Y).toReal = entropy μ T - entropyGiven μ U T at h1
  change (info μ L Y).toReal = entropy μ T - entropyGiven μ L T at h2
  have hk : entropyGiven μ L T = noise n :=
    entropyGiven_known (μ := μ) (L := L) (f := g) hL hg
  have hshift : entropyGiven μ U T = entropyGiven μ U V :=
    entropyGiven_translate (μ := μ) (X := V) (f := f) hU hV hf
  have hChain : info μ L Y = info μ U Y + conditionalInfo μ X Y U := by
    calc
      info μ L Y = info μ Y L := info_comm hL hY
      _ = info μ Y U + conditionalInfo μ Y X U := info_chain hY hX hU
      _ = info μ U Y + conditionalInfo μ X Y U :=
        congrArg₂ (· + ·) (info_comm hY hU) (conditionalInfo_comm hY hX hU)
  have hf' : info μ U Y ≠ ∞ ∧ conditionalInfo μ X Y U ≠ ∞ := by
    exact ENNReal.add_ne_top.mp (hChain ▸ hFin)
  have hadd :
      (info μ L Y).toReal = (info μ U Y).toReal + (conditionalInfo μ X Y U).toReal :=
    (congrArg ENNReal.toReal hChain).trans (ENNReal.toReal_add hf'.1 hf'.2)
  have h1' := h1.trans (congrArg (fun r : ℝ => entropy μ T - r) hshift)
  have h2' := h2.trans (congrArg (fun r : ℝ => entropy μ T - r) hk)
  exact ⟨hf'.2, by linarith only [h1', h2', hadd]⟩

/-- The conditioned single-use gain is bounded by the covariance of the
possibly dependent input coordinates on the transmitting side. -/
theorem conditionalInfo_gaussian_le (B : Matrix (Fin n) (Fin m) ℝ)
    (hX : Measurable X) (hU : Measurable U) (hf : Measurable f) (hZ : Measurable Z)
    (hz : μ.map Z = stdGaussian (Space n)) (hind : IndepFun (fun w => (X w, U w)) Z μ)
    (h₂ : MemLp X 2 μ) (h₂shift : MemLp (f ∘ U) 2 μ) :
    let Y := fun w => B.toEuclideanLin (X w) + f (U w) + Z w
    conditionalInfo μ X Y U ≠ ∞ ∧
      (conditionalInfo μ X Y U).toReal ≤ Real.log (1 + B * covariance μ X * Bᵀ).det / 2 := by
  obtain ⟨hfin, he⟩ := conditionalInfo_gaussian_eq B hX hU hf hZ hz hind h₂ h₂shift
  have hV : Measurable (fun w => B.toEuclideanLin (X w)) :=
    B.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hX
  have hV₂ : MemLp (fun w => B.toEuclideanLin (X w)) 2 μ :=
    h₂.continuousLinearMap_comp B.toEuclideanLin.toContinuousLinearMap
  have hdrop := entropyGiven_le_entropy hU hV
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV₂)
  have hdet := entropy_le_log_det hV hV₂
  rw [covariance_linear B h₂] at hdet
  exact ⟨hfin, he.le.trans ((sub_le_sub_right hdrop _).trans hdet)⟩

end Networks.CutCovariance
