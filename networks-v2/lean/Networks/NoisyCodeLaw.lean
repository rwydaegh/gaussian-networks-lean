import Networks.NoisyCodeTrace
import Networks.EnumNoise

/-!
Independent Gaussian block noises yield exactly the operational law when
concatenated receiver by receiver.
-/

noncomputable section

namespace Networks.NoisyCode

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {b n m : ℕ}

abbrev noiseLaw (ι : Type) [Fintype ι] (n : ℕ) : Measure (Noise ι n) := Enum.noiseLaw ι n

abbrev blockLaw (ι : Type) [Fintype ι] (b n m : ℕ) : Measure (BlockSample ι b n m) :=
  (Letters.Fano.uniform (Fin (m + 1))).prod (Measure.pi fun _ : Fin (b + 1) => noiseLaw ι n)

/-- Concatenation preserves the complete joint law of message and noise. -/
theorem Book.measurePreserving_packSample (B : Book ι L b n m) (T : Rule ι b n) :
    MeasurePreserving (B.packSample T) (blockLaw ι b n m) (B.code T).law := by
  let G := stdGaussian (Space n)
  let W := stdGaussian (Space ((b + 1) * n))
  let μ := Measure.pi fun _ : ι => G
  let U := Letters.Fano.uniform (Fin (m + 1))
  have : IsProbabilityMeasure G := inferInstanceAs (IsProbabilityMeasure (stdGaussian _))
  have : IsProbabilityMeasure W := inferInstanceAs (IsProbabilityMeasure (stdGaussian _))
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  have : IsProbabilityMeasure U := inferInstanceAs (IsProbabilityMeasure (Letters.Fano.uniform _))
  have hpart : MeasurePreserving (fun w : Fin (b + 1) → Noise ι n =>
      (fun j => (w j).1, fun j => (w j).2))
      (Measure.pi fun _ : Fin (b + 1) => noiseLaw ι n)
      ((Measure.pi fun _ : Fin (b + 1) => μ).prod (Measure.pi fun _ : Fin (b + 1) => G)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  have hrelay : MeasurePreserving (fun (w : Fin (b + 1) → ι → Space n) i =>
      packBlock (fun j => w j i))
      (Measure.pi fun _ : Fin (b + 1) => μ) (Measure.pi fun _ : ι => W) :=
    (measurePreserving_pi _ _ (f := fun _ => packBlock) (fun _ => measurePreserving_packBlock)).comp
      (Enum.measurePreserving_transpose (Fin (b + 1)) ι G)
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin (b + 1) => G) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin (b + 1) => μ) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : ι => W) := inferInstance
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin (b + 1) => noiseLaw ι n) := inferInstance
  have hpack : MeasurePreserving (packBlock (b := b + 1) (n := n))
      (Measure.pi fun _ : Fin (b + 1) => G) W := measurePreserving_packBlock
  have hnoise := (hrelay.prod hpack).comp hpart
  exact (Enum.measurePreserving_unassoc (B.code T)).comp ((MeasurePreserving.id U).prod hnoise)

/-- The simulated decoder and the operational decoder have exactly the
same average probability of error for a fixed book. -/
theorem Book.error_eq_simulated (B : Book ι L b n m) (T : Rule ι b n) (H : FullRelayChannel ι) :
    H.error (B.code T) =
      (blockLaw ι b n m).real {w | B.decodeBlocks T (B.simReceive T H w) ≠ w.1} := by
  unfold FullRelayChannel.error
  rw [← (B.measurePreserving_packSample T).map_eq,
    map_measureReal_apply (B.measurePreserving_packSample T).measurable
      (H.measurable_failure (B.code T))]
  congr 1
  ext w
  change (B.code T).decode (H.received (B.code T) (B.packSample T w)) ≠ w.1 ↔
    B.decodeBlocks T (B.simReceive T H w) ≠ w.1
  rw [B.operational_decode T H w]
  rfl

/-- The probability of a decoding error is bounded by the probability that
the true path fails and that of any passing path for a wrong message. -/
theorem Book.error_le_path_events (B : Book ι L b n m) (T : Rule ι b n) (H : FullRelayChannel ι) :
    H.error (B.code T) ≤
      (blockLaw ι b n m).real {w | ¬ B.passes T (B.simReceive T H w) w.1 (B.simPath T H w)} +
      (blockLaw ι b n m).real {w | ∃ a ≠ w.1, B.qualifies T (B.simReceive T H w) a} := by
  let A : Set (BlockSample ι b n m) :=
    {w | ¬ B.passes T (B.simReceive T H w) w.1 (B.simPath T H w)}
  let D : Set (BlockSample ι b n m) :=
    {w | ∃ a ≠ w.1, B.qualifies T (B.simReceive T H w) a}
  have h : {w | B.decodeBlocks T (B.simReceive T H w) ≠ w.1} ⊆ A ∪ D := by
    intro w hw
    by_contra hn
    have ht : B.passes T (B.simReceive T H w) w.1 (B.simPath T H w) :=
      not_not.mp fun hf => hn (Or.inl hf)
    have hu : ∀ a ≠ w.1, ¬ B.qualifies T (B.simReceive T H w) a :=
      fun a ha hpass => hn (Or.inr ⟨a, ha, hpass⟩)
    exact hw (B.decodeBlocks_eq_of_unique T ⟨_, ht⟩ hu)
  rw [B.error_eq_simulated T H]
  exact (measureReal_mono h).trans (measureReal_union_le A D)

end Networks.NoisyCode
