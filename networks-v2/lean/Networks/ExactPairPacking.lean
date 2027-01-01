import Letters.PackingDecoder
import Letters.Flatten
import Letters.Fano
import Networks.Topology
import Mathlib.MeasureTheory.Integral.Average

/-!
Pack separate private and cloud books. The cloud decoder sees the private
word through a unit cross gain, while the private decoder uses the same
books at zero cross gain. The two output words are repaired jointly after
selecting the books.
-/

noncomputable section

namespace Networks.Exact

open MeasureTheory ProbabilityTheory Filter Letters Letters.Channel Letters.Operational
open scoped Classical Topology

private theorem measurable_sections {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Ω] [MeasurableSingletonClass Ω] (E : Ω → Set Y) (hE : ∀ i, MeasurableSet (E i)) :
    MeasurableSet {w : Ω × Y | w.2 ∈ E w.1} := by
  rw [show {w : Ω × Y | w.2 ∈ E w.1} = ⋃ i, ({i} : Set Ω) ×ˢ E i by ext; simp]
  exact MeasurableSet.iUnion fun i => (measurableSet_singleton i).prod (hE i)

private theorem finite_sections {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Finite Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) (γ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (E : Ω → Set Y) (hE : ∀ w, MeasurableSet (E w)) :
    (μ.prod γ).real {w | w.2 ∈ E w.1} = ∫ w, γ.real (E w) ∂μ := by
  let S : Set (Ω × Y) := {w | w.2 ∈ E w.1}
  have hm : MeasurableSet S := measurable_sections E hE
  have hi : Integrable (S.indicator (1 : Ω × Y → ℝ)) (μ.prod γ) :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_indicator_one (hE w)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases h : y ∈ E w <;> simp [S, h])

private theorem finite_average_failure {Ω M Y : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableSpace Y] [Finite Ω] [MeasurableSingletonClass Ω] [Finite M]
    [MeasurableSingletonClass M] (μ : Measure Ω) (ν : Measure M) (γ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (E : Ω → M → Set Y) (hE : ∀ w i, MeasurableSet (E w i)) {r : ℝ}
    (h : ∀ i, (μ.prod γ).real {w | w.2 ∈ E w.1 i} ≤ r) :
    (∫ w, (ν.prod γ).real {z | z.2 ∈ E w z.1} ∂μ) ≤ r := by
  simp_rw [finite_sections ν γ (E _) (hE _)]
  rw [integral_integral_swap (show Integrable (Function.uncurry (fun w i => γ.real (E w i)))
    (μ.prod ν) from Integrable.of_finite)]
  refine (integral_mono Integrable.of_finite (integrable_const r) ?_).trans_eq ?_
  · intro i
    exact (finite_sections μ γ (fun w => E w i) (fun w => hE w i)).symm.trans_le (h i)
  · rw [integral_const, probReal_univ, one_smul]

private theorem finite_average_excess {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    [Finite Ω] [MeasurableSingletonClass Ω] [Finite M] [MeasurableSingletonClass M]
    (μ : Measure Ω) (ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Ω → M → Prop) {r : ℝ} (h : ∀ i, μ.real {w | F w i} ≤ r) :
    (∫ w, ν.real {i | F w i} ∂μ) ≤ r := by
  let f (w : Ω) (i : M) := {j | F w j}.indicator (1 : M → ℝ) i
  have hν (w : Ω) : ν.real {i | F w i} = ∫ i, f w i ∂ν :=
    (integral_indicator_one (Set.toFinite {i | F w i}).measurableSet).symm
  have hμ (i : M) : (∫ w, f w i ∂μ) = μ.real {w | F w i} := by
    rw [← integral_indicator_one (Set.toFinite {w | F w i}).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : F w i <;> simp [f, hw]
  simp_rw [hν]
  rw [integral_integral_swap (show Integrable (Function.uncurry f) (μ.prod ν) from Integrable.of_finite)]
  simp_rw [hμ]
  refine (integral_mono Integrable.of_finite (integrable_const r) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

section Packing

variable (a b : Sender 1)

private def packingRisk (g s d : ℝ) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => Packing.truth a b g)).real
    (Packing.accept a b g (fun _ _ => s) d n)ᶜ + 4 * Real.exp (-(n : ℝ) * d)

private theorem packingRisk_tendsto {g s d : ℝ} (hd : 0 < d)
    (h : ∀ i j : Bool, s + d < a.output b g i j - b.residual g) :
    Tendsto (packingRisk a b g s d) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ) * d)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd)).const_mul 4
  unfold packingRisk
  simpa only [zero_add] using
    (Packing.miss a b g (fun _ _ => s) d (fun i j _ => h i j)).add he

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] {n : ℕ}

private abbrev Seed (n : ℕ) := a.Book Unit A n × b.Book Unit B n

private instance seedSingleton (n : ℕ) :
    MeasurableSingletonClass (Seed a b (A := A) (B := B) n) := by
  let : MeasurableSingletonClass (a.Book Unit A n) := inferInstance
  let : MeasurableSingletonClass (b.Book Unit B n) := inferInstance
  exact inferInstanceAs (MeasurableSingletonClass (a.Book Unit A n × b.Book Unit B n))

private def bookMeasure (n : ℕ) : Measure (Seed a b (A := A) (B := B) n) :=
  (a.bookLaw Unit A n).prod (b.bookLaw Unit B n)

private instance bookMeasure_prob : IsProbabilityMeasure (bookMeasure a b (A := A) (B := B) n) := by
  unfold bookMeasure
  infer_instance

private abbrev Word (n : ℕ) := Fin n → Space 1

private def packedDecoder (g s d : ℝ) (w : Seed a b (A := A) (B := B) n) (y : Word n) : A :=
  (Packing.decoder a b g (fun _ _ => s) d n w y).2

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
private theorem measurable_packedDecoder (g s d : ℝ) (w : Seed a b (A := A) (B := B) n) :
    Measurable (packedDecoder a b g s d w) :=
  measurable_snd.comp (Packing.measurable_decoder_fixed a b g (fun _ _ => s) d n w)

omit [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
private theorem bound_private_trials {g s d : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hA : Real.log (Fintype.card A : ℝ) / n ≤ s) (i : A) (j : B) :
    (a.blockLaw b Unit A Unit B n).real
      {w | packedDecoder a b g s d w.1
        (a.word w.1.1 ((), i) + g • b.word w.1.2 ((), j) + w.2) ≠ i} ≤
      packingRisk a b g s d n := by
  have hcard : (Fintype.card A : ℝ) ≤ Real.exp (n * s) := by
    apply (Real.log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos (α := A))).1
    have hle := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).1 hA
    simpa only [mul_comm s] using hle
  have hle (s₁ s₂ : Bool) : (Packing.count Unit A Unit s₁ s₂ : ℝ) ≤ Real.exp (n * s) := by
    cases s₁ <;> cases s₂ <;> simp [Packing.count, (Real.exp_pos _).le]
    exact (by exact_mod_cast Nat.sub_le (Fintype.card A) 1 :
      ((Fintype.card A - 1 : ℕ) : ℝ) ≤ Fintype.card A).trans hcard
  refine (measureReal_mono (s₂ := {w | Packing.decoder a b g (fun _ _ => s) d n w.1
    (a.word w.1.1 ((), i) + g • b.word w.1.2 ((), j) + w.2) ≠ ((), i)}) ?_ (measure_ne_top (a.blockLaw b Unit A Unit B n) _)).trans ?_
  · intro w hw he
    exact hw (congrArg Prod.snd he)
  exact Packing.decoder_error_le a b g (fun _ _ => s) d n ((), i) ((), j)
    (fun _ _ _ => hs) hle

private abbrev JointLetter := (a.W × a.I) × (b.W × b.I)

private def powerTail (f : JointLetter a b → ℝ) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => a.joint.dist.prod b.joint.dist)).real
    {w | (n : ℝ) < ∑ k, f (w k)}

private theorem powerTail_tendsto {f : JointLetter a b → ℝ}
    (hf : (∫ i, f i ∂a.joint.dist.prod b.joint.dist) < 1) :
    Tendsto (powerTail a b f) atTop (𝓝 0) := by
  unfold powerTail
  simpa only [mul_one] using
    (PackingLLN.upper (measurable_of_finite f) Integrable.of_finite hf)

private def entries (i : A × B) (w : Seed a b (A := A) (B := B) n) :
    Fin n → JointLetter a b :=
  fun k => (a.entry (w.1 k) () i.1, b.entry (w.2 k) () i.2)

omit [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
private theorem entries_pair_preserving (i : A × B) :
    MeasurePreserving (entries a b (n := n) i) (bookMeasure a b n)
      (Measure.pi (fun _ : Fin n => a.joint.dist.prod b.joint.dist)) := by
  let S := a.W × a.I
  let T := b.W × b.I
  have hjoin : MeasurePreserving (fun w : (Fin n → S) × (Fin n → T) => fun k => (w.1 k, w.2 k))
      ((Measure.pi (fun _ : Fin n => a.joint.dist)).prod (Measure.pi (fun _ : Fin n => b.joint.dist)))
      (Measure.pi (fun _ : Fin n => a.joint.dist.prod b.joint.dist)) :=
    (measurePreserving_arrowProdEquivProdArrow S T (Fin n)
      (fun _ => a.joint.dist) (fun _ => b.joint.dist)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow S T (Fin n))
  exact hjoin.comp ((a.entries_preserving ((), i.1) n).prod (b.entries_preserving ((), i.2) n))

private theorem average_bound_two (n : ℕ) {s t d r₁ r₂ : ℝ} (hn : 0 < n)
    (hs : 0 < s) (ht : 0 < t)
    (ha : Real.log (Fintype.card A : ℝ) / n ≤ s)
    (hb : Real.log (Fintype.card B : ℝ) / n ≤ t)
    (hr₁ : packingRisk a b 0 s d n ≤ r₁)
    (hr₂ : packingRisk b a 1 t d n ≤ r₂) :
    let E₁ (w : Seed a b (A := A) (B := B) n) (i : A × B) : Set (Word n) :=
      {z | packedDecoder a b 0 s d w (a.word w.1 ((), i.1) + z) ≠ i.1}
    let E₂ (w : Seed a b (A := A) (B := B) n) (i : A × B) : Set (Word n) :=
      {z | packedDecoder b a 1 t d w.swap
        (b.word w.2 ((), i.2) + a.word w.1 ((), i.1) + z) ≠ i.2}
    let P := (Fano.uniform (A × B)).prod (Measure.pi (fun _ : Fin n => stdGaussian (Space 1)))
    (∫ w, P.real {z | z.2 ∈ E₁ w z.1} ∂bookMeasure a b n) ≤ r₁ ∧
    (∫ w, P.real {z | z.2 ∈ E₂ w z.1} ∂bookMeasure a b n) ≤ r₂ := by
  intro E₁ E₂ P
  let μ := bookMeasure a b (A := A) (B := B) n
  let ν := Fano.uniform (A × B)
  let γ := Measure.pi (fun _ : Fin n => stdGaussian (Space 1))
  have hm₁ (w : Seed a b (A := A) (B := B) n) (i : A × B) : MeasurableSet (E₁ w i) :=
    (measurableSet_eq_fun
      ((measurable_packedDecoder a b 0 s d w).comp (measurable_const.add measurable_id))
      measurable_const).compl
  have hm₂ (w : Seed a b (A := A) (B := B) n) (i : A × B) : MeasurableSet (E₂ w i) :=
    (measurableSet_eq_fun
      ((measurable_packedDecoder b a 1 t d w.swap).comp (measurable_const.add measurable_id))
      measurable_const).compl
  refine ⟨finite_average_failure μ ν γ E₁ hm₁ fun i => ?_,
    finite_average_failure μ ν γ E₂ hm₂ fun i => ?_⟩
  · change (a.blockLaw b Unit A Unit B n).real
      {w | packedDecoder a b 0 s d w.1 (a.word w.1.1 ((), i.1) + w.2) ≠ i.1} ≤ r₁
    simpa only [zero_smul, add_zero] using (bound_private_trials a b hn hs ha i.1 i.2).trans hr₁
  · let Q : Set (Seed b a (A := B) (B := A) n × Word n) :=
      {w | packedDecoder b a 1 t d w.1
        (b.word w.1.1 ((), i.2) + a.word w.1.2 ((), i.1) + w.2) ≠ i.2}
    have hQ : MeasurableSet Q := measurable_sections
      (fun w : Seed b a (A := B) (B := A) n => E₂ w.swap i)
      (fun w => hm₂ w.swap i)
    have hswap := (a.blockLaw_swap b Unit A Unit B n).measureReal_preimage hQ.nullMeasurableSet
    change (a.blockLaw b Unit A Unit B n).real (Prod.map Prod.swap id ⁻¹' Q) =
       (b.blockLaw a Unit B Unit A n).real Q at hswap
    change (a.blockLaw b Unit A Unit B n).real (Prod.map Prod.swap id ⁻¹' Q) ≤ r₂
    rw [hswap]
    have h := (bound_private_trials b a hn ht hb i.2 i.1).trans hr₂
    simpa only [one_smul] using h

/-- Two peak-limited transmitters and the corresponding private and joint
successive decoders, tested against independent uniform labels. -/
def PairBooks (n : ℕ) (l u : ℝ) (A B : Type)
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] (ε : ℝ) : Prop :=
  ∃ (X : A × B → Space n) (Y : B → Space n) (dj : B × Space n → A)
    (dz : Space n → A × B),
    (∀ i, ‖X i‖ ^ 2 ≤ (n : ℝ)) ∧ (∀ b, ‖Y b‖ ^ 2 ≤ (n : ℝ)) ∧
    Measurable dj ∧ Measurable dz ∧
    ((Fano.uniform (A × B)).prod (stdGaussian (Space n))).real
      {w | dj (w.1.2, l • X w.1 + w.2) ≠ w.1.1} ≤ ε ∧
    ((Fano.uniform (A × B)).prod (stdGaussian (Space n))).real
      {w | dz (l • X w.1 + u • Y w.1.2 + w.2) ≠ w.1} ≤ ε

set_option maxHeartbeats 2000000 in
private theorem choose_pair_books {l u s t d α β c ε : ℝ} (hn : 0 < n)
    (hs : 0 < s) (ht : 0 < t) (hα : l * α = 1) (hβ : l * β + u * c = 1)
    (ha : Real.log (Fintype.card A : ℝ) / n ≤ s)
    (hb : Real.log (Fintype.card B : ℝ) / n ≤ t)
    (hJ : packingRisk a b 0 s d n ≤ ε / 4) (hZ : packingRisk b a 1 t d n ≤ ε / 4)
    (hX : powerTail a b (fun i => ‖α • a.X i.1.2 + β • b.X i.2.2‖ ^ 2) n ≤ ε / 4)
    (hY : powerTail a b (fun i => ‖c • b.X i.2.2‖ ^ 2) n ≤ ε / 4) :
    PairBooks (n * 1) l u A B ε := by
  let Ω := Seed a b (A := A) (B := B) n
  let μ := bookMeasure a b (A := A) (B := B) n
  let ν := Fano.uniform (A × B)
  let σ := Measure.pi (fun _ : Fin n => stdGaussian (Space 1))
  let P := ν.prod σ
  let L := flatten n 1
  let xa (w : Ω) (i : A) := a.word w.1 ((), i)
  let yb (w : Ω) (j : B) := b.word w.2 ((), j)
  let da (w : Ω) := packedDecoder a b 0 s d w
  let db (w : Ω) := packedDecoder b a 1 t d w.swap
  let rawX (w : Ω) (i : A × B) := L (α • xa w i.1 + β • yb w i.2)
  let rawY (w : Ω) (j : B) := L (c • yb w j)
  let E₁ (w : Ω) : Set ((A × B) × Word n) := {z | da w (xa w z.1.1 + z.2) ≠ z.1.1}
  let E₂ (w : Ω) : Set ((A × B) × Word n) :=
    {z | db w (yb w z.1.2 + xa w z.1.1 + z.2) ≠ z.1.2}
  let EX (w : Ω) : Set (A × B) := {i | ((n * 1 : ℕ) : ℝ) < ‖rawX w i‖ ^ 2}
  let EY (w : Ω) : Set (A × B) := {i | ((n * 1 : ℕ) : ℝ) < ‖rawY w i.2‖ ^ 2}
  have havgb : (∫ w, P.real (E₁ w) ∂μ) ≤ ε / 4 ∧
      (∫ w, P.real (E₂ w) ∂μ) ≤ ε / 4 :=
    average_bound_two a b n hn hs ht ha hb hJ hZ
  have hx : (∫ w, ν.real (EX w) ∂μ) ≤ ε / 4 := by
    refine finite_average_excess μ ν (fun w i => i ∈ EX w) fun i => ?_
    have hb := (entries_pair_preserving a b (n := n) i).measureReal_preimage
      ((Set.toFinite {x : Fin n → JointLetter a b |
        (n : ℝ) < ∑ k, ‖α • a.X (x k).1.2 + β • b.X (x k).2.2‖ ^ 2}).measurableSet.nullMeasurableSet)
    refine (le_of_eq ?_).trans hX
    unfold powerTail
    rw [← hb]
    apply congrArg μ.real
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, EX, rawX, L, Nat.mul_one, norm_flatten_sq,
      xa, yb, entries, Sender.word, Pi.add_apply, Pi.smul_apply]
  have hy : (∫ w, ν.real (EY w) ∂μ) ≤ ε / 4 := by
    refine finite_average_excess μ ν (fun w i => i ∈ EY w) fun i => ?_
    have hb := (entries_pair_preserving a b (n := n) i).measureReal_preimage
      ((Set.toFinite {x : Fin n → JointLetter a b |
        (n : ℝ) < ∑ k, ‖c • b.X (x k).2.2‖ ^ 2}).measurableSet.nullMeasurableSet)
    refine (le_of_eq ?_).trans hY
    unfold powerTail
    rw [← hb]
    apply congrArg μ.real
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, EY, rawY, L, Nat.mul_one, norm_flatten_sq,
      yb, entries, Sender.word, Pi.smul_apply]
  let loss (w : Ω) := P.real (E₁ w) + P.real (E₂ w) + ν.real (EX w) + ν.real (EY w)
  obtain ⟨w, hw⟩ := exists_le_integral (show Integrable loss μ from Integrable.of_finite)
  have hloss : loss w ≤ ε := by
    refine hw.trans ?_
    unfold loss
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite]
    linarith only [havgb.1, havgb.2, hx, hy]
  let dj (v : B × Space (n * 1)) := da w (L.symm v.2 - (l * β) • yb w v.1)
  let cloud (z : Space (n * 1)) := db w (L.symm z)
  let dz (z : Space (n * 1)) := (da w (L.symm z - yb w (cloud z)), cloud z)
  let X (i : A × B) := Parity.clip (rawX w i)
  let Y (j : B) := Parity.clip (rawY w j)
  have ma : Measurable (da w) := measurable_packedDecoder a b _ _ _ _
  have mb : Measurable (db w) := measurable_packedDecoder b a _ _ _ _
  have my : Measurable (yb w) := measurable_of_finite _
  have mL : Measurable L.symm := measurable_flatten_symm n 1
  have mc : Measurable cloud := mb.comp mL
  have mj : Measurable dj := ma.comp ((mL.comp measurable_snd).sub
    ((my.comp measurable_fst).const_smul (l * β)))
  have mz : Measurable dz := (ma.comp (mL.sub (my.comp mc))).prodMk mc
  have mE₁ : MeasurableSet (E₁ w) :=
    (measurableSet_eq_fun
      (ma.comp (((measurable_of_finite (xa w)).comp measurable_fst.fst).add measurable_snd))
      measurable_fst.fst).compl
  have mE₂ : MeasurableSet (E₂ w) :=
    (measurableSet_eq_fun
      (mb.comp ((((my.comp measurable_fst.snd).add
        ((measurable_of_finite (xa w)).comp measurable_fst.fst))).add measurable_snd))
      measurable_fst.snd).compl
  have hnoise : MeasurePreserving (fun z : (A × B) × Space (n * 1) => (z.1, L.symm z.2))
      (ν.prod (stdGaussian (Space (n * 1)))) P :=
    (MeasurePreserving.id ν).prod (measurePreserving_flatten_symm n 1)
  let q := fun z : (A × B) × Space (n * 1) => (z.1, L.symm z.2)
  let E := E₁ w ∪ E₂ w ∪ Prod.fst ⁻¹' EX w ∪ Prod.fst ⁻¹' EY w
  have mE : MeasurableSet E := ((mE₁.union mE₂).union
    ((Set.toFinite (EX w)).measurableSet.preimage measurable_fst)).union
    ((Set.toFinite (EY w)).measurableSet.preimage measurable_fst)
  have hfst : MeasurePreserving (Prod.fst : (A × B) × Word n → A × B) P ν :=
    measurePreserving_fst
  have hE : (ν.prod (stdGaussian (Space (n * 1)))).real (q ⁻¹' E) ≤ ε := by
    rw [hnoise.measureReal_preimage mE.nullMeasurableSet]
    unfold E
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl).trans ?_
    rw [hfst.measureReal_preimage (Set.toFinite (EX w)).measurableSet.nullMeasurableSet,
      hfst.measureReal_preimage (Set.toFinite (EY w)).measurableSet.nullMeasurableSet]
    exact hloss
  have hj_raw (i : A × B) (z : Space (n * 1)) :
      L.symm (l • rawX w i + z) - (l * β) • yb w i.2 = xa w i.1 + L.symm z := by
    simp only [rawX, map_add, map_smul, LinearEquiv.symm_apply_apply, smul_add, smul_smul, hα, one_smul]
    abel
  have hz_raw (i : A × B) (z : Space (n * 1)) :
      L.symm (l • rawX w i + u • rawY w i.2 + z) = yb w i.2 + xa w i.1 + L.symm z := by
    simp only [rawX, rawY, map_add, map_smul, LinearEquiv.symm_apply_apply, smul_add, smul_smul,
      hα, one_smul]
    have hsum : (l * β) • yb w i.2 + (u * c) • yb w i.2 = yb w i.2 := by
      rw [← add_smul, hβ, one_smul]
    rw [add_assoc (xa w i.1), hsum, add_comm (xa w i.1)]
  have ok {v : (A × B) × Space (n * 1)} (hv : v ∉ q ⁻¹' E) :
      da w (xa w v.1.1 + L.symm v.2) = v.1.1 ∧
      db w (yb w v.1.2 + xa w v.1.1 + L.symm v.2) = v.1.2 ∧
      X v.1 = rawX w v.1 ∧ Y v.1.2 = rawY w v.1.2 := by
    simp only [q, E, Set.mem_preimage, Set.mem_union, not_or] at hv
    exact ⟨not_ne_iff.mp hv.1.1.1, not_ne_iff.mp hv.1.1.2,
      ite_eq_left (le_of_not_gt hv.1.2), ite_eq_left (le_of_not_gt hv.2)⟩
  refine ⟨X, Y, dj, dz, fun _ => Parity.clip_energy _, fun _ => Parity.clip_energy _, mj, mz,
    (measureReal_mono ?_ (measure_ne_top (ν.prod (stdGaussian (Space (n * 1)))) _)).trans hE,
    (measureReal_mono ?_ (measure_ne_top (ν.prod (stdGaussian (Space (n * 1)))) _)).trans hE⟩
  · intro v hv
    by_contra he
    obtain ⟨ha', _, hx', _⟩ := ok he
    exact hv (by simp only [dj, hx', hj_raw, ha'])
  · intro v hv
    by_contra he
    obtain ⟨ha', hb', hx', hy'⟩ := ok he
    have hc : cloud (l • X v.1 + u • Y v.1.2 + v.2) = v.1.2 := by
      simp only [cloud, hx', hy', hz_raw, hb']
    have hr : yb w v.1.2 + xa w v.1.1 + L.symm v.2 - yb w v.1.2 =
        xa w v.1.1 + L.symm v.2 := by abel
    apply hv
    change (da w (L.symm (l • X v.1 + u • Y v.1.2 + v.2) -
      yb w (cloud (l • X v.1 + u • Y v.1.2 + v.2))),
      cloud (l • X v.1 + u • Y v.1.2 + v.2)) = v.1
    rw [hc, hx', hy', hz_raw, hr, ha']

end Packing

/-- Finite private and cloud letters with strict information and power
slack give the required pair of books at every sufficiently large length. -/
theorem finite_pair_books (a b : Sender 1) {l u s t d α β c ε : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hd : 0 < d) (he : 0 < ε)
    (hα : l * α = 1) (hβ : l * β + u * c = 1)
    (hJ : ∀ i j : Bool, s + d < a.output b 0 i j - b.residual 0)
    (hZ : ∀ i j : Bool, t + d < b.output a 1 i j - a.residual 1)
    (hX : (∫ i, ‖α • a.X i.1.2 + β • b.X i.2.2‖ ^ 2 ∂a.joint.dist.prod b.joint.dist) < 1)
    (hY : (∫ i, ‖c • b.X i.2‖ ^ 2 ∂b.joint.dist) < 1) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {A B : Type}
        [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B],
        Real.log (Fintype.card A : ℝ) / n ≤ s →
        Real.log (Fintype.card B : ℝ) / n ≤ t → PairBooks n l u A B ε := by
  have hε : 0 < ε / 4 := by positivity
  have hY' : (∫ i, ‖c • b.X i.2.2‖ ^ 2 ∂a.joint.dist.prod b.joint.dist) < 1 := by
    rw [integral_fun_snd (fun i : b.W × b.I => ‖c • b.X i.2‖ ^ 2), probReal_univ, one_smul]
    exact hY
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((packingRisk_tendsto a b hd hJ).eventually (gt_mem_nhds hε)).and
      (((packingRisk_tendsto b a hd hZ).eventually (gt_mem_nhds hε)).and
        (((powerTail_tendsto a b hX).eventually (gt_mem_nhds hε)).and
          ((powerTail_tendsto a b hY').eventually (gt_mem_nhds hε)))))
  refine ⟨N, fun n hn hNn => ?_⟩
  intro A B _ _ _ _ _ _ _ _ ha hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hN n hNn
  have h := choose_pair_books a b hn hs ht hα hβ ha hb h₁.le h₂.le h₃.le h₄.le
  rwa [Nat.mul_one] at h

end Networks.Exact
