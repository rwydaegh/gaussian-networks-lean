import Networks.NoisyPathChecks
import Networks.NoisyPackingBook

/-! Selection of one deterministic network code from the random ensemble.
The book is selected after averaging over the independent uniform message
and all physical noises. -/

noncomputable section

namespace Networks.NoisyPath

open Letters.Channel MeasureTheory ProbabilityTheory NoisyCode NoisyPacking
open scoped ENNReal

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {b n m : ℕ}

abbrev Tables (L : ι → ℕ) (b n m : ℕ) := Fin (b+1) → Table L n m

def merge (x : Tables L b n m) (z : Fin (b+1) → NoisyCode.Noise ι n) : Sample L b n m :=
  fun j => (z j, x j)

/-- Fubini selection applied to the entire finite collection of random
source words, relay words, proposals and acceptance seeds. -/
theorem exists_table (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    (E : Fin (m+1) → Set (Sample L b n m)) (hE : ∀ a, MeasurableSet (E a))
    (ε : ℝ≥0∞) (hp : ∀ a, sampleLaw L b m P Q (E a) ≤ ε) :
    ∃ x : Tables L b n m, NoisyCode.blockLaw ι b n m
      {w | merge x w.2 ∈ E w.1} ≤ ε := by
  let U := Letters.Fano.uniform (Fin (m+1))
  let Z := Measure.pi fun _ : Fin (b+1) => NoisyPacking.noiseLaw ι n
  let V := Measure.pi fun _ : Fin (b+1) => tableLaw L m P Q
  let W := sampleLaw L b m P Q
  have : IsProbabilityMeasure U := inferInstanceAs (IsProbabilityMeasure (Letters.Fano.uniform _))
  have : IsProbabilityMeasure V := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsProbabilityMeasure Z := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsProbabilityMeasure W := inferInstanceAs (IsProbabilityMeasure (sampleLaw _ _ _ _ _))
  let A : Set (Fin (m+1) × Sample L b n m) := {w | w.2 ∈ E w.1}
  have hA : MeasurableSet A := by
    have he : A = ⋃ a : Fin (m+1), {a} ×ˢ E a := by ext w; simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod (hE a)
  have hAε : (U.prod W) A ≤ ε := by
    rw [Measure.prod_apply hA]
    exact (lintegral_mono (g := fun _ => ε) (fun a => hp a)).trans_eq (by simp)
  let f := fun y : BlockSample ι b n m × Tables L b n m => (y.1.1, merge y.2 y.1.2)
  have hf : MeasurePreserving f ((U.prod Z).prod V) (U.prod W) := by
    have hz : MeasurePreserving (fun z : (Fin (b+1) → NoisyCode.Noise ι n) × Tables L b n m =>
        merge z.2 z.1) (Z.prod V) W :=
      (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _).symm
        (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
    exact ((MeasurePreserving.id U).prod hz).comp (measurePreserving_prodAssoc U Z V)
  have hs := hf.measurable hA
  have he := hf.measure_preimage hA.nullMeasurableSet
  rw [Measure.prod_apply_symm hs] at he
  obtain ⟨x, hx⟩ := exists_le_lintegral (μ := V)
    ((measurable_measure_prodMk_right (μ := U.prod Z) hs).aemeasurable)
  exact ⟨x, hx.trans (he.le.trans hAε)⟩

/-- Per-message probability bounds, including the true path energy checks,
give a deterministic nominal code with the same bound on its risk. -/
theorem exists_book (H : FullRelayChannel ι) (T : Rule ι b n)
    (P : Measure (Space n)) (Q : ι → Measure (Space n))
    [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (Q i)]
    (E : Fin (m+1) → Set (Sample L b n m)) (hE : ∀ a, MeasurableSet (E a))
    (ε : ℝ) (hε : 0 ≤ ε) (hp : ∀ a, sampleLaw L b m P Q (E a) ≤ ENNReal.ofReal ε)
    (hgood : ∀ a w, w ∉ E a →
      let B := book w
      let z := (a, fun j => (w j).1)
      let y := B.simReceive T H z
      let p := B.simPath T H z
      B.passes T y a p ∧ (∀ j, powerOK b (B.candidate y a p j)) ∧
        ∀ a' ≠ a, ¬ B.qualifies T y a') :
    ∃ B : Book ι L b n m, risk (B.code T) H (((b+2)*n : ℕ) : ℝ) ≤ ε := by
  obtain ⟨x, hx⟩ := exists_table P Q E hE _ hp
  let B := toBook x
  refine ⟨B, ?_⟩
  have hr := B.measurePreserving_packSample T
  unfold risk
  rw [← hr.measureReal_preimage (measurableSet_bad _ _ _).nullMeasurableSet, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans hx)).trans_eq
    (ENNReal.toReal_ofReal hε)
  intro w hw
  by_contra he
  obtain ⟨ht, hp', hu⟩ := hgood w.1 (merge x w.2) he
  exact not_bad B T H w ht hp' hu hw

end Networks.NoisyPath
