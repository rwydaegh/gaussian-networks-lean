import Networks.ExactBase
import Networks.ExactMessage
import Networks.IdealError

/-!
The uniform packet supplies the correct one-row law for the core and
independent indices for the superposed books. The latter remains true
when the parity depends on the entire array of cell messages.
-/

noncomputable section
namespace Networks.Exact

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory

theorem first_at_Z {l u p : ℝ} (hl : 0 < l) (hu : 0 < u) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (1 + (l * Real.sqrt (1-p) + u)^2 / (1 + l^2*p)) / 2 =
      f l u p - j l p := by
  have hp0 := hp.1
  have hden : 0 < 1 + l^2*p := by positivity
  have hnum : 0 < 1 + l^2 + u^2 + 2*l*u*Real.sqrt (1-p) := by positivity
  have heq : 1 + (l * Real.sqrt (1-p) + u)^2 / (1 + l^2*p) =
      (1 + l^2 + u^2 + 2*l*u*Real.sqrt (1-p)) / (1 + l^2*p) := by
    field_simp
    linear_combination l^2 * Real.sq_sqrt (sub_nonneg.mpr hp.2)
  unfold f j
  rw [heq, Real.log_div hnum.ne' hden.ne']
  ring

namespace PacketLengths
variable {m k n : ℕ} (L : PacketLengths k)

def extras (x : Fin m → (i : Fin k) → L.Cell i) :=
  fun t i => (x t i).2.1

def masked (h : L.privateLen ≤ L.parityLen) (m : ℕ) : Equiv.Perm (L.Message m) where
  toFun x := (x.1, L.privateIndex h (L.parityIndex (L.extras x.1)) x.2.1, x.2.2)
  invFun x := (x.1, L.decodeFresh h (L.parityIndex (L.extras x.1)) x.2.1, x.2.2)
  left_inv x := by simp
  right_inv x := by
    have hc : ∀ a b : PayloadBits L.privateLen, a + (b + a) = b := by
      intro a b
      funext i
      exact (by decide : ∀ x y : ZMod 2, x + (y + x) = y) (a i) (b i)
    simp only [privateIndex, decodeFresh, hc]

/-- Masking with the parity suffix preserves the independent product law
of P and Q under the uniform packet. -/
theorem masked_law (h : L.privateLen ≤ L.parityLen) (m : ℕ) :
    MeasurePreserving (fun x : L.Message m =>
      (L.privateIndex h (L.parityIndex (L.extras x.1)) x.2.1, x.2.2))
      (Fano.uniform (L.Message m))
      ((Fano.uniform (PayloadBits L.privateLen)).prod (Fano.uniform (PayloadBits L.freshLen))) := by
  have hs : MeasurePreserving Prod.snd (Fano.uniform (L.Message m))
      ((Fano.uniform (PayloadBits L.privateLen)).prod (Fano.uniform (PayloadBits L.freshLen))) := by
    unfold Message
    rw [uniform_prod_finite, uniform_prod_finite (PayloadBits L.privateLen)]
    exact measurePreserving_snd
  exact hs.comp (measurePreserving_uniform_equiv (L.masked h m))

private theorem uniform_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] :
    MeasurePreserving Prod.fst (Fano.uniform (A × B)) (Fano.uniform A) := by
  rw [uniform_prod_finite]
  exact measurePreserving_fst

private theorem coreRow_law (v : Fin k → User n)
    (e : (i : Fin k) → PayloadBits (L.core i) ≃ (v i).M) (a : Fin m) :
    MeasurePreserving (fun w : L.Message m => fun i => e i (w.1 a i).1.1)
      (Fano.uniform (L.Message m)) (ScalarIC.messages v) := by
  let CoreRow := (i : Fin k) → L.Cell i
  have hrow : MeasurePreserving (fun w : L.Message m => w.1 a)
      (Fano.uniform (L.Message m)) (Fano.uniform CoreRow) :=
    (uniform_eval a).comp uniform_fst
  have hcell (i : Fin k) : MeasurePreserving (fun x : L.Cell i => e i x.1.1)
      (Fano.uniform (L.Cell i)) (Fano.uniform (v i).M) :=
    (measurePreserving_uniform_equiv (e i)).comp (uniform_fst.comp uniform_fst)
  refine (show MeasurePreserving (fun w : CoreRow => fun i => e i (w i).1.1)
    (Fano.uniform CoreRow) (ScalarIC.messages v) from ?_).comp hrow
  change MeasurePreserving _ (Fano.uniform ((i : Fin k) → L.Cell i)) _
  rw [uniform_pi_finite]
  refine ⟨measurable_of_finite _, ?_⟩
  rw [ScalarIC.messages, Measure.pi_map_pi (fun i => (hcell i).measurable.aemeasurable)]
  simp only [MeasurePreserving.map_eq (hcell _)]

/-- Relabel the core code with the exact bit strings allocated by the
payload. Under the uniform source law its local ideal error tests are
bounded by the given core code's joint failure probability. -/
theorem ideal_core (H : ScalarIC (Fin k)) (v : Fin k → User n)
    (hv : ∀ i, (v i).energy 1) (hcard : ∀ i, Fintype.card (v i).M = 2 ^ L.core i) :
    ∃ (enc : (i : Fin k) → PayloadBits (L.core i) → Space n)
      (dec : (i : Fin k) → Space n → PayloadBits (L.core i)),
      (∀ i x, ‖enc i x‖ ^ 2 ≤ (n : ℝ)) ∧ (∀ i, Measurable (dec i)) ∧
      ∀ (a : Fin m) (i : Fin k),
        ((Fano.uniform (L.Message m)).prod (stdGaussian (Space n))).real
        {w | dec i (H.signal (fun j => enc j (w.1.1 a j).1.1) i + w.2) ≠ (w.1.1 a i).1.1} ≤
          H.jointError v := by
  classical
  let e (i : Fin k) : PayloadBits (L.core i) ≃ (v i).M :=
    Fintype.equivOfCardEq ((card_payloadBits (L.core i)).trans (hcard i).symm)
  let enc (i : Fin k) (x : PayloadBits (L.core i)) := (v i).X (e i x)
  let dec (i : Fin k) := (e i).symm ∘ (v i).decode
  refine ⟨enc, dec, fun i x => by simpa only [mul_one] using hv i (e i x),
    fun i => (measurable_of_finite _).comp (v i).measurable_decode, ?_⟩
  intro a i
  let Lifted := L.Message m × Space n
  let Partial := ScalarIC.Messages v × Space n
  let proj : Lifted → Partial := fun w => (fun j => e j (w.1.1 a j).1.1, w.2)
  let read : ScalarIC.Sample v → Partial := fun w => (w.1, w.2 i)
  let Bad : Set Partial :=
    {w | (v i).decode (H.signal (fun j => (v j).X (w.1 j)) i + w.2) ≠ w.1 i}
  have hproj : MeasurePreserving proj
      ((Fano.uniform (L.Message m)).prod (stdGaussian (Space n)))
      ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    (coreRow_law L v e a).prod (MeasurePreserving.id _)
  have hread : MeasurePreserving read (ScalarIC.law v)
      ((ScalarIC.messages v).prod (stdGaussian (Space n))) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval _ i)
  have hBad : MeasurableSet Bad := by
    have hs : Measurable (fun w : ScalarIC.Messages v => H.signal (fun j => (v j).X (w j)) i) :=
      measurable_of_finite _
    exact (measurableSet_eq_fun
      ((v i).measurable_decode.comp ((hs.comp measurable_fst).add measurable_snd))
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hset : {w : Lifted | dec i (H.signal (fun j => enc j (w.1.1 a j).1.1) i + w.2) ≠
      (w.1.1 a i).1.1} = proj ⁻¹' Bad := by
    ext w
    change (e i).symm ((v i).decode _) ≠ _ ↔ (v i).decode _ ≠ e i (w.1.1 a i).1.1
    simp only [ne_eq, Equiv.symm_apply_eq]
    rfl
  rw [hset, hproj.measureReal_preimage hBad.nullMeasurableSet,
    ← hread.measureReal_preimage hBad.nullMeasurableSet]
  exact measureReal_mono (fun _ hw => ⟨i, hw⟩) (measure_ne_top (ScalarIC.law v) _)

end PacketLengths
end Networks.Exact
