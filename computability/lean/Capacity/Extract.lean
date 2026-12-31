import Capacity.Operational
import Capacity.Pack
import Letters.TrialBooks
import Mathlib.MeasureTheory.Integral.Average

/-! Select deterministic packed codes from the finite random books and
repair words that exceed the input energy constraint. -/

noncomputable section

namespace Capacity.Channel

open MeasureTheory ProbabilityTheory Letters Letters.Operational

section Averaging

variable {Ω M Y : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace Y]
    [Finite Ω] [MeasurableSingletonClass Ω] [Finite M] [MeasurableSingletonClass M]
    (μ : Measure Ω) (ν : Measure M) (γ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]

private theorem sections (E : Ω → Set Y) (hE : ∀ w, MeasurableSet (E w)) :
    (μ.prod γ).real {w | w.2 ∈ E w.1} = ∫ w, γ.real (E w) ∂μ := by
  let S : Set (Ω × Y) := {w | w.2 ∈ E w.1}
  have hm : MeasurableSet S := by
    have h : S = ⋃ w, ({w} : Set Ω) ×ˢ E w := by ext; simp [S]
    rw [h]
    exact MeasurableSet.iUnion fun w => (measurableSet_singleton w).prod (hE w)
  have hi : Integrable (S.indicator (1 : Ω × Y → ℝ)) (μ.prod γ) :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [← integral_indicator_one hm, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← integral_indicator_one (hE w)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    by_cases h : y ∈ E w <;> simp [S, h])

private theorem average_bound (f : Ω → M → ℝ) {r : ℝ}
    (h : ∀ i, (∫ w, f w i ∂μ) ≤ r) :
    (∫ w, ∫ i, f w i ∂ν ∂μ) ≤ r := by
  rw [integral_integral_swap (show Integrable (Function.uncurry f) (μ.prod ν)
    from Integrable.of_finite)]
  refine (integral_mono Integrable.of_finite (integrable_const r) h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private theorem average_failure (E : Ω → M → Set Y)
    (hE : ∀ w i, MeasurableSet (E w i)) {r : ℝ}
    (h : ∀ i, (μ.prod γ).real {w | w.2 ∈ E w.1 i} ≤ r) :
    (∫ w, (ν.prod γ).real {z | z.2 ∈ E w z.1} ∂μ) ≤ r := by
  simp_rw [sections ν γ (E _) (hE _)]
  exact average_bound μ ν (fun w i => γ.real (E w i)) fun i =>
    (sections μ γ (fun w => E w i) (fun w => hE w i)).symm.trans_le (h i)

private theorem average_excess (F : Ω → M → Prop) {r : ℝ}
    (h : ∀ i, μ.real {w | F w i} ≤ r) :
    (∫ w, ν.real {i | F w i} ∂μ) ≤ r := by
  have hm (w : Ω) : MeasurableSet {i | F w i} := Set.toFinite _ |>.measurableSet
  simp_rw [← integral_indicator_one (hm _)]
  refine average_bound μ ν (fun w i => {j | F w j}.indicator 1 i) fun i => ?_
  refine le_trans (le_of_eq ?_) (h i)
  rw [← integral_indicator_one (Set.toFinite {w | F w i}).measurableSet]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : F w i <;> simp [hw]

end Averaging

section Repair

variable (H : Capacity.Channel) (k : ℕ) (u v : User (H.d*k))

private theorem jointError_le :
    H.jointError k u v ≤
      (through (H.lift k H.h11) u).error (through (H.lift k H.h12) v) 1 +
      (through (H.lift k H.h22) v).error (through (H.lift k H.h21) u) 1 := by
  rw [← first_error, ← second_error]
  exact measureReal_union_le _ _

private theorem jointError_repair (P Q : ℝ) :
    H.jointError k (u.repair P) (v.repair Q) ≤ H.jointError k u v + u.excess P + v.excess Q := by
  let A := {i | (H.d*k : ℕ) * P < ‖u.X i‖ ^ 2}
  let B := {j | (H.d*k : ℕ) * Q < ‖v.X j‖ ^ 2}
  let C : Set (Sample u v) := {w | w.1.1 ∈ A}
  let D : Set (Sample u v) := {w | w.1.2 ∈ B}
  have hC : (law u v).real C = u.excess P := by
    have h : MeasurePreserving (fun w : Sample u v => w.1.1) (law u v) (Fano.uniform u.M) :=
      measurePreserving_fst.comp measurePreserving_fst
    exact h.measureReal_preimage (Set.toFinite A).measurableSet.nullMeasurableSet
  have hD : (law u v).real D = v.excess Q := by
    have h : MeasurePreserving (fun w : Sample u v => w.1.2) (law u v) (Fano.uniform v.M) :=
      measurePreserving_snd.comp measurePreserving_fst
    exact h.measureReal_preimage (Set.toFinite B).measurableSet.nullMeasurableSet
  let F := failure₁ (through (H.lift k H.h11) u) (through (H.lift k H.h12) v) 1 ∪
    failure₂ (through (H.lift k H.h21) u) (through (H.lift k H.h22) v) 1
  have hsub :
      failure₁ (through (H.lift k H.h11) (u.repair P)) (through (H.lift k H.h12) (v.repair Q)) 1 ∪
      failure₂ (through (H.lift k H.h21) (u.repair P)) (through (H.lift k H.h22) (v.repair Q)) 1
        ⊆ (F ∪ C) ∪ D := by
    intro w hw
    by_cases h₁ : ‖u.X w.1.1‖ ^ 2 ≤ (H.d*k : ℕ) * P
    · by_cases h₂ : ‖v.X w.1.2‖ ^ 2 ≤ (H.d*k : ℕ) * Q
      · have hx : (u.repair P).X w.1.1 = u.X w.1.1 := ite_eq_left h₁
        have hy : (v.repair Q).X w.1.2 = v.X w.1.2 := ite_eq_left h₂
        change u.decode ((H.lift k H.h11).toEuclideanLin ((u.repair P).X w.1.1) +
          (1 : ℝ) • (H.lift k H.h12).toEuclideanLin ((v.repair Q).X w.1.2) + w.2.1) ≠ w.1.1 ∨
          v.decode ((H.lift k H.h22).toEuclideanLin ((v.repair Q).X w.1.2) +
          (1 : ℝ) • (H.lift k H.h21).toEuclideanLin ((u.repair P).X w.1.1) + w.2.2) ≠ w.1.2 at hw
        rw [hx, hy] at hw
        exact Or.inl (Or.inl hw)
      · exact Or.inr (lt_of_not_ge h₂)
    · exact Or.inl (Or.inr (lt_of_not_ge h₁))
  rw [← hC, ← hD]
  refine (measureReal_mono (μ := law u v) hsub).trans ?_
  exact (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)

variable {Ω : Type} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U V : Ω → User (H.d*k))
    {P Q ε η r s : ℝ}

private theorem select_repaired
    (h₁ : (∫ w, (through (H.lift k H.h11) (U w)).error
      (through (H.lift k H.h12) (V w)) 1 ∂μ) ≤ ε)
    (h₂ : (∫ w, (through (H.lift k H.h22) (V w)).error
      (through (H.lift k H.h21) (U w)) 1 ∂μ) ≤ η)
    (h₃ : (∫ w, (U w).excess P ∂μ) ≤ r)
    (h₄ : (∫ w, (V w).excess Q ∂μ) ≤ s) :
    ∃ w, H.jointError k ((U w).repair P) ((V w).repair Q) ≤ ε + η + r + s := by
  let loss (w : Ω) :=
    (through (H.lift k H.h11) (U w)).error (through (H.lift k H.h12) (V w)) 1 +
    (through (H.lift k H.h22) (V w)).error (through (H.lift k H.h21) (U w)) 1 +
    (U w).excess P + (V w).excess Q
  obtain ⟨w, hw⟩ := exists_le_integral (show Integrable loss μ from Integrable.of_finite)
  refine ⟨w, (jointError_repair H k (U w) (V w) P Q).trans ?_⟩
  have hb : H.jointError k (U w) (V w) + (U w).excess P + (V w).excess Q ≤ loss w :=
    add_le_add_left (add_le_add_left (jointError_le H k (U w) (V w)) _) _
  refine hb.trans (hw.trans ?_)
  unfold loss
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

end Repair

section Assembly

open Letters.Channel

variable (H : Capacity.Channel) (k : ℕ) {m : ℕ}
    {M N : Type} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    [MeasurableSpace M] [MeasurableSpace N]
    [MeasurableSingletonClass M] [MeasurableSingletonClass N]

local notation "γ" => Measure.pi (fun _ : Fin m => stdGaussian (Space (H.d*k)))

/-- Pack the transmitted blocks and unpack the receiver's observations. -/
private def assemble (X : M → Fin m → Space (H.d*k))
    (d : (Fin m → Space (H.d*k)) → M) (hd : Measurable d) :
    User (H.d*(k*m)) where
  M := M
  X i := H.pack k m (X i)
  decode := d ∘ (H.pack k m).symm
  measurable_decode := hd.comp (H.measurable_pack_symm k m)

private theorem assemble_error (X : M → Fin m → Space (H.d*k))
    (Y : N → Fin m → Space (H.d*k))
    (d : (Fin m → Space (H.d*k)) → M) (e : (Fin m → Space (H.d*k)) → N)
    (hd : Measurable d) (he : Measurable e) (A B : Matrix (Fin H.d) (Fin H.d) ℚ) :
    (through (H.lift (k*m) A) (assemble H k X d hd)).error
      (through (H.lift (k*m) B) (assemble H k Y e he)) 1 =
      (((Fano.uniform M).prod (Fano.uniform N)).prod γ).real
      {w | d ((fun t => (H.lift k A).toEuclideanLin (X w.1.1 t)) +
        (fun t => (H.lift k B).toEuclideanLin (Y w.1.2 t)) + w.2) ≠ w.1.1} := by
  let X' (i : M) (t : Fin m) := (H.lift k A).toEuclideanLin (X i t)
  let Y' (j : N) (t : Fin m) := (H.lift k B).toEuclideanLin (Y j t)
  let E : Set ((M × N) × (Fin m → Space (H.d*k))) :=
    {w | d (X' w.1.1 + Y' w.1.2 + w.2) ≠ w.1.1}
  have hm : MeasurableSet E := by
    have hX : Measurable X' := measurable_of_finite _
    have hY : Measurable Y' := measurable_of_finite _
    exact (measurableSet_eq_fun
      (hd.comp (((hX.comp measurable_fst.fst).add
        (hY.comp measurable_fst.snd)).add measurable_snd)) measurable_fst.fst).compl
  let μ := (Fano.uniform M).prod (Fano.uniform N)
  have h := (MeasurePreserving.id μ).prod (H.measurePreserving_pack_symm k m)
  refine Eq.trans ?_ (h.measureReal_preimage hm.nullMeasurableSet)
  change (μ.prod (stdGaussian (Space (H.d*(k*m))))).real
    {w | d ((H.pack k m).symm ((H.lift (k*m) A).toEuclideanLin (H.pack k m (X w.1.1)) +
      (1 : ℝ) • (H.lift (k*m) B).toEuclideanLin (H.pack k m (Y w.1.2)) + w.2)) ≠ w.1.1} = _
  simp only [one_smul, ← H.pack_lift, map_add, LinearEquiv.symm_apply_apply]
  rfl

private theorem assemble_excess (X : M → Fin m → Space (H.d*k))
    (d : (Fin m → Space (H.d*k)) → M) (hd : Measurable d) (P : ℝ) :
    (assemble H k X d hd).excess P =
      (Fano.uniform M).real {i | (m : ℝ) * (H.d*k : ℕ) * P < ∑ t, ‖X i t‖ ^ 2} := by
  change (Fano.uniform M).real {i | ((H.d*(k*m) : ℕ) : ℝ) * P < ‖H.pack k m (X i)‖ ^ 2} = _
  simp only [H.norm_pack_sq, ← Nat.cast_mul, show H.d*(k*m) = m*(H.d*k) by ac_rfl]

variable {S T : Type} [MeasurableSpace S] [MeasurableSpace T]
    [Finite S] [Finite T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : S → M → Fin m → Space (H.d*k)) (Y : T → N → Fin m → Space (H.d*k))
    (d : S × T → (Fin m → Space (H.d*k)) → M) (e : T × S → (Fin m → Space (H.d*k)) → N)
    (hd : ∀ w, Measurable (d w)) (he : ∀ w, Measurable (e w))
    {P ε r : ℝ}

private theorem expected_error (A B : Matrix (Fin H.d) (Fin H.d) ℚ)
    (h : ∀ i j, ((μ.prod ν).prod γ).real
      {w | d w.1 ((fun t => (H.lift k A).toEuclideanLin (X w.1.1 i t)) +
        (fun t => (H.lift k B).toEuclideanLin (Y w.1.2 j t)) + w.2) ≠ i} ≤ ε) :
    (∫ w, (through (H.lift (k*m) A) (assemble H k (X w.1) (d w) (hd w))).error
      (through (H.lift (k*m) B) (assemble H k (Y w.2) (e w.swap) (he w.swap))) 1 ∂μ.prod ν) ≤ ε := by
  simp_rw [assemble_error]
  refine average_failure (μ.prod ν) ((Fano.uniform M).prod (Fano.uniform N)) γ
    (fun w z => {y | d w ((fun t => (H.lift k A).toEuclideanLin (X w.1 z.1 t)) +
      (fun t => (H.lift k B).toEuclideanLin (Y w.2 z.2 t)) + y) ≠ z.1}) ?_
    (fun z => h z.1 z.2)
  exact fun w _ => (measurableSet_eq_fun
    ((hd w).comp (measurable_const.add measurable_id)) measurable_const).compl

omit [Finite T] [MeasurableSingletonClass T] in
private theorem expected_excess
    (h : ∀ i, μ.real {w | (m : ℝ) * (H.d*k : ℕ) * P < ∑ t, ‖X w i t‖ ^ 2} ≤ r) :
    (∫ w, (assemble H k (X w.1) (d w) (hd w)).excess P ∂μ.prod ν) ≤ r := by
  simp_rw [assemble_excess]
  rw [integral_fun_fst (fun w => (Fano.uniform M).real
    {i | (m : ℝ) * (H.d*k : ℕ) * P < ∑ t, ‖X w i t‖ ^ 2}), probReal_univ, one_smul]
  exact average_excess μ (Fano.uniform M)
    (fun w i => (m : ℝ) * (H.d*k : ℕ) * P < ∑ t, ‖X w i t‖ ^ 2) h

end Assembly

open Letters.Channel

variable (H : Capacity.Channel) (k : ℕ) {m : ℕ} (u v : Sender (H.d*k))
    {C P D R : Type} [Fintype C] [Fintype P] [Fintype D] [Fintype R]
    [Nonempty C] [Nonempty P] [Nonempty D] [Nonempty R]
    [MeasurableSpace C] [MeasurableSpace P] [MeasurableSpace D] [MeasurableSpace R]
    [MeasurableSingletonClass C] [MeasurableSingletonClass P]
    [MeasurableSingletonClass D] [MeasurableSingletonClass R]
    {ε η : ℝ}

/-- Select two books jointly and repair the over-budget words, preserving the
message alphabets. The packed codes use both receivers' actual link matrices. -/
theorem extract_code
    (d : u.Book C P m × v.Book D R m → (Fin m → Space (H.d*k)) → C × P)
    (e : v.Book D R m × u.Book C P m → (Fin m → Space (H.d*k)) → D × R)
    (hd : ∀ w, Measurable (d w)) (he : ∀ w, Measurable (e w))
    (h₁ : ∀ i j, (u.blockLaw v C P D R m).real
      {w | d w.1 ((fun t => (H.lift k H.h11).toEuclideanLin (u.word w.1.1 i t)) +
        (fun t => (H.lift k H.h12).toEuclideanLin (v.word w.1.2 j t)) + w.2) ≠ i} ≤ ε)
    (h₂ : ∀ j i, (v.blockLaw u D R C P m).real
      {w | e w.1 ((fun t => (H.lift k H.h22).toEuclideanLin (v.word w.1.1 j t)) +
        (fun t => (H.lift k H.h21).toEuclideanLin (u.word w.1.2 i t)) + w.2) ≠ j} ≤ η) :
    ∃ U V : User (H.d*(k*m)), U.energy (1/2) ∧ V.energy (1/2) ∧
      U.rate = Real.log (Fintype.card (C × P)) / ((m * (H.d*k) : ℕ) : ℝ) ∧
      V.rate = Real.log (Fintype.card (D × R)) / ((m * (H.d*k) : ℕ) : ℝ) ∧
      H.jointError (k*m) U V ≤ ε + η + u.powerRisk (1/2) m + v.powerRisk (1/2) m := by
  have : Finite (u.Book C P m) := inferInstance
  have : Finite (v.Book D R m) := inferInstance
  have : MeasurableSingletonClass (u.Book C P m) := inferInstance
  have : MeasurableSingletonClass (v.Book D R m) := inferInstance
  let μ := u.bookLaw C P m
  let ν := v.bookLaw D R m
  let U (w : u.Book C P m × v.Book D R m) := assemble H k (u.word w.1) (d w) (hd w)
  let V (w : u.Book C P m × v.Book D R m) := assemble H k (v.word w.2) (e w.swap) (he w.swap)
  have hU := expected_error H k μ ν u.word v.word d e hd he H.h11 H.h12 h₁
  have hV := expected_error H k ν μ v.word u.word e d he hd H.h22 H.h21 h₂
  have hx := expected_excess H k μ ν u.word d hd (P := 1/2) (r := u.powerRisk (1/2) m)
    (fun i => (u.word_power_real i (1/2) m).le)
  have hy := expected_excess H k ν μ v.word e he (P := 1/2) (r := v.powerRisk (1/2) m)
    (fun j => (v.word_power_real j (1/2) m).le)
  rw [← integral_prod_swap] at hV hy
  obtain ⟨w, hw⟩ := select_repaired H (k*m) (μ.prod ν) U V hU hV hx hy
  refine ⟨(U w).repair (1/2), (V w).repair (1/2), (U w).repair_energy (by norm_num),
    (V w).repair_energy (by norm_num), ?_, ?_, hw⟩
  · change Real.log (Fintype.card (C × P)) / ((H.d*(k*m) : ℕ) : ℝ) = _
    rw [show H.d*(k*m) = m*(H.d*k) by ac_rfl]
  · change Real.log (Fintype.card (D × R)) / ((H.d*(k*m) : ℕ) : ℝ) = _
    rw [show H.d*(k*m) = m*(H.d*k) by ac_rfl]

end Capacity.Channel
