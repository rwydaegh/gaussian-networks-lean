import Networks.BlockSpace
import Networks.CoreModel
import Networks.Payload
import Mathlib.Basic.ENNReal.BigOperators

/-!
The uniform binary payload projects onto the product law of a core code.
Consequently a local receiver's ideal core test has at most the core's
joint decoding error.
-/

noncomputable section

namespace Networks

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem uniform_prod_finite (A B : Type*) [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] :
    Fano.uniform (A × B) = (Fano.uniform A).prod (Fano.uniform B) := by
  apply Measure.ext_of_singleton
  intro p
  let a := p.1
  let b := p.2
  rw [show {p} = {a} ×ˢ {b} by simp [a, b], Measure.prod_prod,
    Set.singleton_prod_singleton]
  simp only [Fano.uniform, Fintype.card_prod, Nat.cast_mul, smul_apply, smul_eq_mul,
    Measure.count_singleton, mul_one]
  exact ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))

theorem uniform_pi_finite {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] :
    Fano.uniform ((i : ι) → A i) = Measure.pi (fun i => Fano.uniform (A i)) := by
  classical
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.pi_singleton]
  simp only [Fano.uniform, smul_apply, smul_eq_mul, Measure.count_singleton,
    mul_one, Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))

theorem measurePreserving_uniform_equiv {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (e : A ≃ B) :
    MeasurePreserving e (Fano.uniform A) (Fano.uniform B) := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_finite e) (measurableSet_singleton x)]
  rw [show e ⁻¹' {x} = {e.symm x} by
    ext a
    simp [Equiv.eq_symm_apply]]
  simp [Fano.uniform, Fintype.card_congr e]

private theorem uniform_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] :
    MeasurePreserving Prod.fst (Fano.uniform (A × B)) (Fano.uniform A) := by
  rw [uniform_prod_finite]
  exact measurePreserving_fst

namespace Parity

variable {m k n l u : ℕ} {r : Fin k → ℕ}

private theorem coreRow_law (v : Fin k → User n)
    (e : (i : Fin k) → PayloadBits (r i) ≃ (v i).M) (a : Fin m) :
    MeasurePreserving (fun w : PayloadMessage m k l r u => fun i => e i (w.1 a i).1)
      (Fano.uniform (PayloadMessage m k l r u)) (ScalarIC.messages v) := by
  let CoreRow := (i : Fin k) → PayloadCell l (r i)
  have hrow : MeasurePreserving (fun w : PayloadMessage m k l r u => w.1 a)
      (Fano.uniform (PayloadMessage m k l r u)) (Fano.uniform CoreRow) :=
    (uniform_eval a).comp uniform_fst
  have hcell (i : Fin k) : MeasurePreserving (fun x : PayloadCell l (r i) => e i x.1)
      (Fano.uniform (PayloadCell l (r i))) (Fano.uniform (v i).M) :=
    (measurePreserving_uniform_equiv (e i)).comp uniform_fst
  refine (show MeasurePreserving (fun w : CoreRow => fun i => e i (w i).1)
    (Fano.uniform CoreRow) (ScalarIC.messages v) from ?_).comp hrow
  change MeasurePreserving _ (Fano.uniform ((i : Fin k) → PayloadCell l (r i))) _
  rw [uniform_pi_finite]
  refine ⟨measurable_of_finite _, ?_⟩
  rw [ScalarIC.messages, Measure.pi_map_pi (fun i => (hcell i).measurable.aemeasurable)]
  simp only [MeasurePreserving.map_eq (hcell _)]

/-- Relabel the core code with the exact bit strings allocated by the
payload. Under the uniform source law its local ideal error tests are
bounded by the given core code's joint failure probability. -/
theorem ideal_core (H : ScalarIC (Fin k)) (v : Fin k → User n)
    (hv : ∀ i, (v i).energy 1) (hcard : ∀ i, Fintype.card (v i).M = 2 ^ r i) :
    ∃ (enc : (i : Fin k) → PayloadBits (r i) → Space n)
      (dec : (i : Fin k) → Space n → PayloadBits (r i)),
      (∀ i x, ‖enc i x‖ ^ 2 ≤ (n : ℝ)) ∧ (∀ i, Measurable (dec i)) ∧
      ∀ (a : Fin m) (i : Fin k),
        ((Fano.uniform (PayloadMessage m k l r u)).prod (stdGaussian (Space n))).real
        {w | dec i (H.signal (fun j => enc j (w.1.1 a j).1) i + w.2) ≠ (w.1.1 a i).1} ≤
          H.jointError v := by
  classical
  let e (i : Fin k) : PayloadBits (r i) ≃ (v i).M :=
    Fintype.equivOfCardEq ((card_payloadBits (r i)).trans (hcard i).symm)
  let enc (i : Fin k) (x : PayloadBits (r i)) := (v i).X (e i x)
  let dec (i : Fin k) := (e i).symm ∘ (v i).decode
  refine ⟨enc, dec, fun i x => by simpa only [mul_one] using hv i (e i x),
    fun i => (measurable_of_finite _).comp (v i).measurable_decode, ?_⟩
  intro a i
  let Lifted := PayloadMessage m k l r u × Space n
  let Partial := ScalarIC.Messages v × Space n
  let proj : Lifted → Partial := fun w => (fun j => e j (w.1.1 a j).1, w.2)
  let read : ScalarIC.Sample v → Partial := fun w => (w.1, w.2 i)
  let Bad : Set Partial :=
    {w | (v i).decode (H.signal (fun j => (v j).X (w.1 j)) i + w.2) ≠ w.1 i}
  have hproj : MeasurePreserving proj
      ((Fano.uniform (PayloadMessage m k l r u)).prod (stdGaussian (Space n)))
      ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    (coreRow_law v e a).prod (MeasurePreserving.id _)
  have hread : MeasurePreserving read (ScalarIC.law v)
      ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval _ i)
  have hBad : MeasurableSet Bad := by
    have hs : Measurable (fun w : ScalarIC.Messages v => H.signal (fun j => (v j).X (w j)) i) :=
      measurable_of_finite _
    exact (measurableSet_eq_fun
      ((v i).measurable_decode.comp ((hs.comp measurable_fst).add measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hset : {w : Lifted | dec i (H.signal (fun j => enc j (w.1.1 a j).1) i + w.2) ≠
      (w.1.1 a i).1} = proj ⁻¹' Bad := by
    ext w
    change (e i).symm ((v i).decode _) ≠ _ ↔ (v i).decode _ ≠ e i (w.1.1 a i).1
    simp only [ne_eq, Equiv.symm_apply_eq]
    rfl
  rw [hset, hproj.measureReal_preimage hBad.nullMeasurableSet,
    ← hread.measureReal_preimage hBad.nullMeasurableSet]
  exact measureReal_mono (fun _ hw => ⟨i, hw⟩) (measure_ne_top (ScalarIC.law v) _)

end Parity
end Networks
