import Networks.RelayBridge
import Networks.EnumNoise

/-! The message and all earlier noises are independent of any selection
of distinct receiver noises at the current channel use. -/

noncomputable section

namespace Networks.CutConverse

open Letters.Channel MeasureTheory ProbabilityTheory WithLp

variable {ι : Type} {n d : ℕ} (c : RelayCode ι n)

/-- Index the sink by `none` and each relay by `some i`. -/
def noise (w : c.Sample) (i : Option ι) (t : Fin n) : ℝ :=
  match i with
  | none => w.2 t
  | some j => w.1.2 j t

theorem measurable_noise (i : Option ι) (t : Fin n) :
    Measurable (fun w => noise c w i t) := by
  have ht : Measurable (fun x : Space n => x t) :=
    (measurable_pi_apply t).comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable
  cases i with
  | none => exact ht.comp measurable_snd
  | some j => exact ht.comp ((measurable_pi_apply j).comp measurable_fst.snd)

theorem measurable_noiseVec (t : Fin n) (e : Fin d ↪ Option ι) :
    Measurable (fun w => toLp 2 (fun j => noise c w (e j) t)) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (Measurable.of_eval fun j => measurable_noise c (e j) t)

variable [Fintype ι]

private abbrev white (I : Type) [Fintype I] := Measure.pi fun _ : I => gaussianReal 0 1

private theorem toSpace (k : ℕ) :
    MeasurePreserving (toLp 2) (white (Fin k)) (stdGaussian (Space k)) :=
  ⟨(MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurable, map_pi_eq_stdGaussian⟩

/-- Write the product law in chronological order, including the sink. -/
private theorem chronological :
    MeasurePreserving (fun w : c.Sample => (w.1.1, fun t i => noise c w i t)) c.law
      ((Letters.Fano.uniform c.M).prod (Measure.pi fun _ : Fin n => white (Option ι))) := by
  let join := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Space n)).symm
  have hj : MeasurePreserving join (Enum.noiseLaw ι n)
      (Measure.pi fun _ : Option ι => stdGaussian (Space n)) :=
    ⟨join.measurable, Measure.pi_map_piOptionEquivProd (fun _ : Option ι => stdGaussian (Space n))⟩
  have hr := measurePreserving_pi (fun _ : Option ι => stdGaussian (Space n))
    (fun _ => white (Fin n)) (f := fun _ => (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
    (fun _ => (toSpace n).symm (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
  have ht := Enum.measurePreserving_transpose (Option ι) (Fin n) (gaussianReal 0 1)
  have h := ((MeasurePreserving.id (Letters.Fano.uniform c.M)).prod
    (ht.comp (hr.comp hj))).comp (Enum.measurePreserving_reassoc c)
  convert h using 1
  funext w
  refine Prod.ext rfl ?_
  funext t i
  cases i <;> rfl

private theorem selected (e : Fin d ↪ Option ι) :
    MeasurePreserving (fun x : Option ι → ℝ => toLp 2 (fun j => x (e j)))
      (white (Option ι)) (stdGaussian (Space d)) := by
  have hi := iIndepFun_pi (μ := fun _ : Option ι => gaussianReal 0 1)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hs : iIndepFun (fun j (x : Option ι → ℝ) => x (e j)) (white (Option ι)) :=
    hi.precomp e.injective
  have hp : MeasurePreserving (fun x : Option ι → ℝ => fun j => x (e j))
      (white (Option ι)) (white (Fin d)) := by
    refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (e j)), ?_⟩
    rw [hs.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable)]
    exact congrArg Measure.pi (funext fun j =>
      (measurePreserving_eval (fun _ : Option ι => gaussianReal 0 1) (e j)).map_eq)
  exact (toSpace d).comp hp

private theorem pullback {Ω Ω' A B : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace B] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : Ω → Ω'} {x : Ω' → A} {y : Ω' → B}
    (hg : MeasurePreserving g μ ν) (hx : Measurable x) (hy : Measurable y)
    (hi : IndepFun x y ν) : IndepFun (x ∘ g) (y ∘ g) μ := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hx.comp hg.measurable).aemeasurable
    (hy.comp hg.measurable).aemeasurable).mpr ?_
  have h := hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  rw [← hg.map_eq, Measure.map_map (hx.prodMk hy) hg.measurable,
    Measure.map_map hx hg.measurable, Measure.map_map hy hg.measurable] at h
  exact h

private def history (t : Fin n) (w : c.Sample) :
    c.M × (Set.Iio t → Option ι → ℝ) := (w.1.1, fun s i => noise c w i s)

private theorem history_indep (t : Fin n) :
    IndepFun (history c t) (fun w i => noise c w i t) c.law := by
  have hi := iIndepFun_pi (μ := fun _ : Fin n => white (Option ι))
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hd : Disjoint (Set.Iio t) ({t} : Set (Fin n)) := by simp
  have hind := (hi.indepFun_set _ _ hd (fun s => measurable_pi_apply s)).comp
    measurable_id (measurable_pi_apply (⟨t, rfl⟩ : ({t} : Set (Fin n))))
  have hm : Measurable (fun x : Fin n → Option ι → ℝ => fun s : Set.Iio t => x s) :=
    Measurable.of_eval fun s => measurable_pi_apply s.val
  have h := RelayChannel.indep_prod_left (Letters.Fano.uniform c.M) hm (measurable_pi_apply t) hind
  exact pullback (chronological c) (measurable_fst.prodMk (hm.comp measurable_snd))
    ((measurable_pi_apply t).comp measurable_snd) h

/-- Fill the unknown current and future noises by zeros. -/
private def replay (t : Fin n) (p : c.M × (Set.Iio t → Option ι → ℝ)) : c.Sample :=
  let word := fun i : Option ι => toLp 2 (fun s : Fin n => if h : s < t then p.2 ⟨s,h⟩ i else 0)
  ((p.1, fun j => word (some j)), word none)

omit [Fintype ι] in
private theorem measurable_replay (t : Fin n) : Measurable (replay c t) := by
  have hm (i : Option ι) : Measurable (fun p : c.M × (Set.Iio t → Option ι → ℝ) =>
      toLp 2 (fun s : Fin n => if h : s < t then p.2 ⟨s,h⟩ i else 0)) := by
    apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
    apply Measurable.of_eval
    intro s
    by_cases h : s < t
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply i).comp
        ((measurable_pi_apply (⟨s,h⟩ : Set.Iio t)).comp measurable_snd)
    · simp only [dite_eq_right h]
      exact measurable_const
  exact (measurable_fst.prodMk (Measurable.of_eval (fun j => hm (some j)))).prodMk (hm none)

/-- Any measurable statistic determined by the message and earlier noises
is independent of the selected current noises, which have the white law. -/
theorem fresh (t : Fin n) (e : Fin d ↪ Option ι) {A : Type} [MeasurableSpace A]
    (f : c.Sample → A) (hf : Measurable f)
    (hp : ∀ w w', w.1.1 = w'.1.1 →
      (∀ i s, s < t → noise c w i s = noise c w' i s) → f w = f w') :
    IndepFun f (fun w => toLp 2 (fun j => noise c w (e j) t)) c.law ∧
      c.law.map (fun w => toLp 2 (fun j => noise c w (e j) t)) = stdGaussian (Space d) := by
  have he : (f ∘ replay c t) ∘ history c t = f := by
    funext w
    refine hp _ _ rfl ?_
    intro i s hs
    cases i <;> simp [noise, replay, history, hs]
  have hi := (history_indep c t).comp (hf.comp (measurable_replay c t)) (selected e).measurable
  rw [he] at hi
  refine ⟨hi, ?_⟩
  have ht := (measurePreserving_eval (fun _ : Fin n => white (Option ι)) t).comp
    (measurePreserving_snd.comp (chronological c))
  exact ((selected e).comp ht).map_eq

end Networks.CutConverse
