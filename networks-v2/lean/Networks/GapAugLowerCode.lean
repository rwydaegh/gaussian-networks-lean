import Networks.GapAugModel
import Networks.GapAugLowerBooks
import Networks.GapAugLowerSlots

/-! Local tests and a causal code for the augmented gate network. -/

noncomputable section

namespace Networks.Gap.AugLower

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace
open Parity.AnalogBooks (miss measurable_miss)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p l n : ℕ} {a : ι → ℕ}
local notation "V" => AugNode m p ι
local notation "Msg" => Packet a

structure Books {ι : Type} (a : ι → ℕ) (l n : ℕ) where
  src : Parity.UnitLink (Packet a) n
  gate : (i : ι) → Parity.UnitLink (PayloadBits (a i)) n
  enc : (i : ι) → Parity.Tx (PayloadBits (a i)) n
  dec : (i : ι) → Parity.Rx (PayloadBits (a i)) n
  dest : (i : ι) → Parity.UnitLink (PayloadBits (a i)) l

def delay : V → Fin 8
  | .first _ => 1
  | .main (.R _) => 2
  | .main (.P _) => 3
  | .main (.E _) | .pad _ => 4
  | .main (.H _) | .main (.U _) => 5
  | .main (.D _) => 6
  | .last _ => 7

def readAt (focus : ι) : V → Fin 8
  | .first _ => 0
  | .main (.R _) => if m = 0 then 0 else 1
  | .main (.P _) => 2
  | .main (.E _) | .pad _ => 3
  | .main (.H i) => if p ≠ 0 ∧ i = focus then 4 else 3
  | .main (.U _) => 4
  | .main (.D _) => 5
  | .last _ => 6

def sinkAt (m : ℕ) : Fin 8 := if m = 0 then 6 else 7

variable (B : Books a l n) (hs : Fintype.card ι * l ≤ n) (focus : ι)

def slot (i : ι) : Fin l ↪ Fin n := slotIndex hs (Fintype.equivFin ι i)

def Books.relay : V → Space n → Space n
  | .first _ => bankForward
  | .last _ => slotMap hs bankForward
  | .pad j => if j.val = 0 then (B.gate focus).tx.send ∘ (B.gate focus).rx.read else fun _ => 0
  | .main (.R i) => fun y => (B.gate i).tx.send (B.src.rx.read y i)
  | .main (.P i) | .main (.H i) => (B.gate i).tx.send ∘ (B.gate i).rx.read
  | .main (.E i) => (B.enc i).send ∘ (B.gate i).rx.read
  | .main (.U i) => (B.gate i).tx.send ∘ (B.dec i).read
  | .main (.D i) => fun y => put (slot hs i) ((B.dest i).tx.send ((B.gate i).rx.read y))

def Books.decode (y : Space n) : Msg := fun i =>
  (B.dest i).rx.read (take (slot hs i) y)

omit [DecidableEq ι] in
theorem Books.measurable_decode : Measurable (B.decode hs) := by
  apply Measurable.of_eval
  intro i
  exact (B.dest i).rx.meas.comp (take (slot hs i)).continuous_of_finiteDimensional.measurable

def Books.pipeline : Pipeline V Msg n where
  delay := delay
  readAt := readAt focus
  past := by
    intro i
    cases i with
    | first | last | pad => simp only [delay, readAt]; decide
    | main i =>
      cases i with
      | R => simp only [delay, readAt]; split <;> decide
      | H => simp only [delay, readAt]; split <;> decide
      | P | E | U | D => simp only [delay, readAt]; decide
  sinkAt := sinkAt m
  source := B.src.tx.send
  peak_source := B.src.tx.peak
  relay := B.relay hs focus
  peak_relay := by
    intro v y
    cases v with
    | first => exact bankForward_peak _
    | last => exact slotMap_peak hs bankForward_peak _
    | pad j =>
      simp only [Books.relay]
      split
      · exact (B.gate focus).tx.peak _
      · simp
    | main v =>
      cases v with
      | R | P | E | H | U => exact Parity.Tx.peak _ _
      | D i =>
        rw [Books.relay, put_norm_sq]
        have hl : l ≤ n := (Nat.le_mul_of_pos_left l (Fintype.card_pos_iff.mpr ⟨i⟩)).trans hs
        exact ((B.dest i).tx.peak _).trans (by exact_mod_cast hl)
  measurable_relay := by
    intro v
    cases v with
    | first => exact bankForward_measurable
    | last => exact slotMap_measurable hs bankForward_measurable
    | pad j =>
      simp only [Books.relay]
      split
      · exact (measurable_of_finite (B.gate focus).tx.send).comp (B.gate focus).rx.meas
      · exact measurable_const
    | main v =>
      cases v with
      | R i => exact (measurable_of_finite (fun x : Msg => (B.gate i).tx.send (x i))).comp B.src.rx.meas
      | P i | H i => exact (measurable_of_finite (B.gate i).tx.send).comp (B.gate i).rx.meas
      | E i => exact (measurable_of_finite (B.enc i).send).comp (B.gate i).rx.meas
      | U i => exact (measurable_of_finite (B.gate i).tx.send).comp (B.dec i).meas
      | D i =>
        exact (measurable_of_finite (fun x => put (slot hs i) ((B.dest i).tx.send x))).comp
          (B.gate i).rx.meas
  decode := B.decode hs

private def ingressIndex (i : ι) : Fin m ⊕ Unit ↪ V where
  toFun
    | .inl j => .first j
    | .inr _ => .main (.R i)
  inj' := by
    rintro (j | _) (j' | _) h
    · injection h with h'
      exact congrArg Sum.inl h'
    · cases h
    · cases h
    · rfl

private def lastIndex : Fin m ↪ V where
  toFun := AugNode.last
  inj' := by
    intro j j' h
    injection h

def inNoise (i : ι) (z : Pipeline.Noise V n) : BankNoise m n :=
  (fun j => z.1 (.first j), z.1 (.main (.R i)))

def outNoise (i : ι) (z : Pipeline.Noise V n) : BankNoise m l :=
  (fun j => take (slot hs i) (z.1 (.last j)), take (slot hs i) z.2)

omit [DecidableEq ι] in
private theorem inNoise_law (i : ι) :
    MeasurePreserving (inNoise (m := m) (p := p) (n := n) i)
      (Pipeline.noiseLaw V n) (bankNoiseLaw m n) := by
  let γ := stdGaussian (Space n)
  have he := select_pi (ingressIndex (m := m) (p := p) i) γ
  have hsplit := (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Unit => γ)).comp he
  have hright : MeasurePreserving (fun z : Unit → Space n => z ()) (Measure.pi (fun _ : Unit => γ)) γ :=
    measurePreserving_eval _ ()
  exact ((MeasurePreserving.id _).prod hright).comp (hsplit.comp measurePreserving_fst)

omit [DecidableEq ι] in
private theorem outNoise_law (i : ι) :
    MeasurePreserving (outNoise (m := m) (p := p) hs i)
      (Pipeline.noiseLaw V n) (bankNoiseLaw m l) := by
  have he := select_pi (lastIndex (m := m) (p := p) (ι := ι)) (stdGaussian (Space n))
  have ht := take_gaussian (slot hs i)
  exact ((measurePreserving_pi _ _ (fun _ : Fin m => ht)).comp he).prod ht

def readNoise (v : V) (w : Msg × Pipeline.Noise V n) : Msg × Space n := (w.1, w.2.1 v)

private theorem readNoise_law (v : V) :
    MeasurePreserving (readNoise (a := a) (n := n) v)
      ((Fano.uniform Msg).prod (Pipeline.noiseLaw V n))
      ((Fano.uniform Msg).prod (stdGaussian (Space n))) :=
  (MeasurePreserving.id _).prod ((measurePreserving_eval _ v).comp measurePreserving_fst)

private theorem sourceTest_law (i : ι) :
    MeasurePreserving (fun w : Msg × Pipeline.Noise V n => (w.1, inNoise i w.2))
      ((Fano.uniform Msg).prod (Pipeline.noiseLaw V n))
      ((Fano.uniform Msg).prod (bankNoiseLaw m n)) :=
  (MeasurePreserving.id (Fano.uniform Msg)).prod (inNoise_law (m := m) (p := p) i)

private theorem destTest_law (i : ι) :
    MeasurePreserving (fun w : Msg × Pipeline.Noise V n => (w.1, outNoise hs i w.2))
      ((Fano.uniform Msg).prod (Pipeline.noiseLaw V n))
      ((Fano.uniform Msg).prod (bankNoiseLaw m l)) :=
  (MeasurePreserving.id (Fano.uniform Msg)).prod (outNoise_law (m := m) (p := p) hs i)

variable (C : ScalarIC ι) (h : ι → ℚ)
local notation "g" => (endpointGain (Fintype.card ι) : ℝ)

def Books.gateMiss (i : ι) : Set (Msg × Space n) :=
  miss (B.gate i).rx (fun x => (h i : ℝ) • (B.gate i).tx.send (x i)) (fun x => x i)

def Books.coreMiss (i : ι) : Set (Msg × Space n) :=
  miss (B.dec i) (fun x => C.signal (fun j => (B.enc j).send (x j)) i) (fun x => x i)

def Books.sourceMiss : Set (Msg × BankNoise m n) :=
  endpointMiss g B.src.rx B.src.tx.send id

def Books.destMiss (i : ι) : Set (Msg × BankNoise m l) :=
  endpointMiss g (B.dest i).rx (fun x => (B.dest i).tx.send (x i)) (fun x => x i)

def Books.bad : V ⊕ ι → Set (Msg × Pipeline.Noise V n)
  | .inl (.main (.R i)) => (fun w => (w.1, inNoise i w.2)) ⁻¹' B.sourceMiss
  | .inl (.main (.P i)) => readNoise (.main (.P i)) ⁻¹' B.gateMiss h i
  | .inl (.main (.E i)) => readNoise (.main (.E i)) ⁻¹' B.gateMiss h i
  | .inl (.main (.H i)) => readNoise (.main (.H i)) ⁻¹' B.gateMiss h i
  | .inl (.main (.D i)) => readNoise (.main (.D i)) ⁻¹' B.gateMiss h i
  | .inl (.main (.U i)) => readNoise (.main (.U i)) ⁻¹' B.coreMiss C i
  | .inl (.pad j) => readNoise (.pad j) ⁻¹' B.gateMiss h focus
  | .inl (.first _) | .inl (.last _) => ∅
  | .inr i => (fun w => (w.1, outNoise hs i w.2)) ⁻¹' B.destMiss i

theorem Books.measurable_bad (v : V ⊕ ι) : MeasurableSet (B.bad hs focus C h v) := by
  rcases v with v | i
  · cases v with
    | first | last => exact MeasurableSet.empty
    | pad j =>
      exact (measurable_miss _ _ _).preimage (readNoise_law (.pad j)).measurable
    | main v =>
      cases v with
      | R i =>
        exact (measurable_endpointMiss _ _ _ _).preimage
          (sourceTest_law (m := m) (p := p) (a := a) (n := n) i).measurable
      | P i | E i | H i | U i | D i =>
        exact (measurable_miss _ _ _).preimage (readNoise_law (.main _)).measurable
  · exact (measurable_endpointMiss _ _ _ _).preimage
      (destTest_law (m := m) (p := p) (a := a) hs i).measurable

structure Books.Reliable (δ : ℝ) : Prop where
  source : ((Fano.uniform Msg).prod (bankNoiseLaw m n)).real B.sourceMiss ≤ δ
  gate : ∀ i, ((Fano.uniform Msg).prod (stdGaussian (Space n))).real (B.gateMiss h i) ≤ δ
  core : ∀ i, ((Fano.uniform Msg).prod (stdGaussian (Space n))).real (B.coreMiss C i) ≤ δ
  dest : ∀ i, ((Fano.uniform Msg).prod (bankNoiseLaw m l)).real (B.destMiss i) ≤ δ

private theorem badBound {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure A} {f : Ω → A} (hf : MeasurePreserving f μ ν)
    {s : Set A} (hm : MeasurableSet s) {δ : ℝ} (hb : ν.real s ≤ δ) : μ.real (f ⁻¹' s) ≤ δ := by
  rwa [hf.measureReal_preimage hm.nullMeasurableSet]

theorem Books.small_bad {δ : ℝ} (hδ : 0 ≤ δ) (L : B.Reliable (m := m) C h δ)
    (v : V ⊕ ι) :
    ((Fano.uniform Msg).prod (Pipeline.noiseLaw V n)).real (B.bad hs focus C h v) ≤ δ := by
  rcases v with v | i
  · cases v with
    | first | last => simpa [Books.bad] using hδ
    | pad j =>
      exact badBound (readNoise_law (.pad j)) (measurable_miss _ _ _) (L.gate focus)
    | main v =>
      cases v with
      | R i =>
        exact badBound (sourceTest_law (m := m) (p := p) (a := a) (n := n) i)
          (measurable_endpointMiss _ _ _ _) L.source
      | U i =>
        exact badBound (readNoise_law (.main (.U i))) (measurable_miss _ _ _) (L.core i)
      | P i | E i | H i | D i =>
        exact badBound (readNoise_law (.main _)) (measurable_miss _ _ _) (L.gate i)
  · exact badBound (destTest_law (m := m) (p := p) (a := a) hs i)
      (measurable_endpointMiss _ _ _ _) (L.dest i)

end Networks.Gap.AugLower
