import Networks.BookAPI
import Networks.IdealError
import Networks.Digital
import Networks.PairBooks

/-!
# Local physical codes for the parity relay

The digital books are shared by all consumers of each broadcast. The
decoder at U stores the side information from one block and removes the
next block's simultaneous broadcasts before decoding its core index.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory Letters.Channel PayloadCell
open scoped Classical

variable {m k n l u : ℕ} {r : Fin k → ℕ} {R δ : ℝ}

variable (H : ScalarIC (Fin k)) (A : Gains m (Fin k))

/-- The non-digital links consist of the unit-gain links, the pair of
clipped root books and the original core. -/
structure UnitLink (α : Type) [MeasurableSpace α] (n : ℕ) where
  tx : Tx α n
  rx : Rx α n

structure AnalogBooks (m k n l : ℕ) (r : Fin k → ℕ) (u : ℕ) where
  gate1 : Fin m → (i : Fin k) → UnitLink (First l r i) n
  gate2 : Fin m → (i : Fin k) → UnitLink (Second l r i) n
  common : Fin m → (i : Fin k) → UnitLink (First l r i) n
  bypassLink : Fin m → (i : Fin k) → UnitLink (Second l r i) n
  X : Tx (PayloadMessage m k l r u) n
  Y : Tx (PayloadMessage m k l r u) n
  parity : Rx (PayloadParity k l r) n
  fresh : Rx (PayloadBits u) n
  enc : (i : Fin k) → Tx (PayloadBits (r i)) n
  dec : (i : Fin k) → Rx (PayloadBits (r i)) n

namespace AnalogBooks

variable {H A} (D : DigitalBooks H A n l r u R) (B : AnalogBooks m k n l r u)

local notation "Msg" => PayloadMessage m k l r u
local notation "V" => Node m (Fin k)

def ideal (v : V) (x : Msg) : Space n :=
  match v with
  | .rootA a i => (B.gate1 a i).tx.send (gateA (x.1 a i))
  | .rootB a i => (B.gate2 a i).tx.send (gateB (x.1 a i))
  | .rootX => B.X.send x
  | .rootY => B.Y.send x
  | .A a i => (D.aBook i).send (gateA (x.1 a i))
  | .B a i => (D.bBook i).send (gateB (x.1 a i))
  | .J => D.jBook.send (payloadGridParity x.1)
  | .Z => D.zBook.send x.2
  | .E a i => (B.enc i).send (x.1 a i).1
  | .H a i | .U a i => (B.common a i).tx.send (coherent (gateA (x.1 a i)) (gateB (x.1 a i)))
  | .L a i => (B.bypassLink a i).tx.send (bypass (gateA (x.1 a i)) (gateB (x.1 a i)))
  | .D a i => (D.dBook i).send (coherent (gateA (x.1 a i)) (gateB (x.1 a i)))
  | .F a i => (D.fBook i).send (bypass (gateA (x.1 a i)) (gateB (x.1 a i)))

def relay (v : V) (y : Fin 6 → Space n) : Space n :=
  match v with
  | .rootA a i => (B.gate1 a i).tx.send (gateA ((D.root.read (y 0)).1 a i))
  | .rootB a i => (B.gate2 a i).tx.send (gateB ((D.root.read (y 0)).1 a i))
  | .rootX => B.X.send (D.root.read (y 0))
  | .rootY => B.Y.send (D.root.read (y 0))
  | .A a i => (D.aBook i).send ((B.gate1 a i).rx.read (y 1))
  | .B a i => (D.bBook i).send ((B.gate2 a i).rx.read (y 1))
  | .J => D.jBook.send (B.parity.read (y 1))
  | .Z => D.zBook.send (B.fresh.read (y 1))
  | .E a i => (B.enc i).send ((D.toE a i).read (y 2)).1
  | .H a i =>
    let p := (D.pair a i).read (y 2)
    (B.common a i).tx.send (coherent p.1 p.2)
  | .L a i =>
    let p := (D.pair a i).read (y 2)
    (B.bypassLink a i).tx.send (bypass p.1 p.2)
  | .U a i =>
    let p := (D.store a i).read (y 2)
    let w := (B.dec i).read ((D.peel a i).read (y 3))
    (B.common a i).tx.send (payloadCoherentU a i w p.1 p.2)
  | .D a i => (D.dBook i).send ((B.common a i).rx.read (y 4))
  | .F a i => (D.fBook i).send ((B.bypassLink a i).rx.read (y 4))

private theorem meas_read {α β : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) (g : Rx α n) (i : Fin 6) :
    Measurable (fun y : Fin 6 → Space n => f (g.read (y i))) :=
  (measurable_of_finite f).comp (g.meas.comp (measurable_pi_apply i))

theorem measurable_relay (v : V) : Measurable (relay D B v) := by
  cases v with
  | rootA a i => exact meas_read (fun x : Msg => (B.gate1 a i).tx.send (gateA (x.1 a i))) D.root 0
  | rootB a i => exact meas_read (fun x : Msg => (B.gate2 a i).tx.send (gateB (x.1 a i))) D.root 0
  | rootX => exact meas_read B.X.send D.root 0
  | rootY => exact meas_read B.Y.send D.root 0
  | A a i => exact meas_read (D.aBook i).send (B.gate1 a i).rx 1
  | B a i => exact meas_read (D.bBook i).send (B.gate2 a i).rx 1
  | J => exact meas_read D.jBook.send B.parity 1
  | Z => exact meas_read D.zBook.send B.fresh 1
  | E a i => exact meas_read (fun x => (B.enc i).send x.1) (D.toE a i) 2
  | H a i => exact meas_read (fun x => (B.common a i).tx.send (coherent x.1 x.2)) (D.pair a i) 2
  | L a i => exact meas_read (fun x => (B.bypassLink a i).tx.send (bypass x.1 x.2)) (D.pair a i) 2
  | U a i =>
    let f := fun x : PayloadBits (r i) × PayloadParity k l r ×
        ({b : Fin m // b ≠ a} → Second l r i) =>
      (B.common a i).tx.send (payloadCoherentU a i x.1 x.2.1 x.2.2)
    exact (measurable_of_finite f).comp (((B.dec i).meas.comp
      ((D.peel a i).meas.comp (measurable_pi_apply 3))).prodMk
        ((D.store a i).meas.comp (measurable_pi_apply 2)))
  | D a i => exact meas_read (D.dBook i).send (B.common a i).rx 4
  | F a i => exact meas_read (D.fBook i).send (B.bypassLink a i).rx 4

def pipeline : Pipeline V Msg n where
  delay := offset
  source := D.src.send
  peak_source := D.src.peak
  relay := relay D B
  measurable_relay := measurable_relay D B
  peak_relay := by intro v y; cases v <;> simp only [relay] <;> apply Tx.peak
  past := by
    intro v x y h
    cases v <;> simp only [relay, offset] at *
    all_goals simp (disch := decide) only [h]
  decode := D.sink.read
  measurable_decode := D.sink.meas

/-- Failure of a scalar decoder on a prescribed ideal incoming waveform. -/
def miss {M α : Type} [MeasurableSpace α] (rx : Rx α n) (signal : M → Space n)
    (label : M → α) : Set (M × Space n) :=
  {w | rx.read (signal w.1 + w.2) ≠ label w.1}

theorem measurable_miss {M α : Type} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (rx : Rx α n)
    (signal : M → Space n) (label : M → α) : MeasurableSet (miss rx signal label) :=
  (measurableSet_eq_fun
    (rx.meas.comp (((measurable_of_finite signal).comp measurable_fst).add measurable_snd))
    ((measurable_of_finite label).comp measurable_fst)).compl

def unitMiss {M α : Type} [MeasurableSpace α] (link : UnitLink α n) (label : M → α) :=
  miss link.rx (link.tx.send ∘ label) label

def event (H : ScalarIC (Fin k)) : Option V → Set (Msg × Space n)
  | some (.A a i) => unitMiss (B.gate1 a i) (fun x => gateA (x.1 a i))
  | some (.B a i) => unitMiss (B.gate2 a i) (fun x => gateB (x.1 a i))
  | some .J => miss B.parity (fun x => g k • halfSum (B.X.send x) (B.Y.send x))
      (fun x => payloadGridParity x.1)
  | some .Z => miss B.fresh (fun x => h • halfDiff (B.X.send x) (B.Y.send x)) Prod.snd
  | some (.U a i) => miss (B.dec i)
      (fun x => H.signal (fun j => (B.enc j).send (x.1 a j).1) i) (fun x => (x.1 a i).1)
  | some (.D a i) => unitMiss (B.common a i) (fun x => coherent (gateA (x.1 a i)) (gateB (x.1 a i)))
  | some (.F a i) => unitMiss (B.bypassLink a i) (fun x => bypass (gateA (x.1 a i)) (gateB (x.1 a i)))
  | _ => ∅

theorem measurable_event (i : Option V) : MeasurableSet (B.event H i) := by
  rcases i with _ | i
  · exact MeasurableSet.empty
  cases i <;> simp only [event, unitMiss] <;> first | apply measurable_miss | exact MeasurableSet.empty

private theorem correctU (a : Fin m) (i : Fin k) (x : Msg)
    (tx : Fin 6 → V → Space n) (z : Fin 6 → Space n)
    (ht : ∀ j, level j < level (.U a i) → tx (offset j) j = ideal D B j x)
    (hs : ∀ t j, level j < level (.U a i) → tx t j = 0 ∨ ∃ y, tx t j = ideal D B j y)
    (hp : ∀ t j, ‖tx t j‖^2 ≤ (n : ℝ))
    (hz : ∀ t, ‖z t‖ ≤ R * Real.sqrt n)
    (hok : (x, z 3) ∉ B.event H (some (.U a i))) :
    relay D B (.U a i) (fun t => mix (tx t) (gain H A (2 ^ k) (1/4) (.U a i)) + z t) =
      ideal D B (.U a i) x := by
  let residual := fun t => H.signal (fun j => tx t (.E a j)) i + z t
  have hr (t) : ‖residual t‖ ≤ coreRadius H i R * Real.sqrt n :=
    core_residual H i _ _ (fun j => hp t (.E a j)) (hz t)
  have he (t) : mix (tx t) (gain H A (2 ^ k) (1/4) (.U a i)) + z t =
      side A (tx t) a i + residual t := by
    rw [mix_U, add_comm _ (side _ _ _ _), add_assoc]
  have hstore := D.store_ok a i (payloadGridParity x.1) (fun b => gateB (x.1 b i)) (tx 2)
    _ (ht .J (by simp [level])) (fun b => ht (.B b i) (by simp [level])) (hr 2)
  have hpeel : (D.peel a i).read (side A (tx 3) a i + residual 3) = residual 3 := by
    apply D.peel_ok _ _ _ _ _ _ (hr 3)
    · rcases hs 3 .J (by simp [level]) with h | ⟨y,hy⟩
      · exact Or.inl h
      · exact Or.inr ⟨payloadGridParity y.1,hy⟩
    · intro b
      rcases hs 3 (.B b i) (by simp [level]) with h | ⟨y,hy⟩
      · exact Or.inl h
      · exact Or.inr ⟨gateB (y.1 b i),hy⟩
  have hcore : (B.dec i).read (residual 3) = (x.1 a i).1 := by
    have hc : (fun j => tx 3 (.E a j)) = fun j => (B.enc j).send (x.1 a j).1 :=
      funext fun j => ht (.E a j) (by simp [level])
    unfold residual
    rw [hc]
    exact not_ne_iff.mp hok
  simp only [relay, ideal, he, hstore, hpeel, hcore]
  exact congrArg (B.common a i).tx.send (coherent_recovery (fun b => x.1 b i) a)

private theorem correct (v : V) (x : Msg) (src : Fin 6 → Space n)
    (tx : Fin 6 → V → Space n) (z : Fin 6 → Space n)
    (hsrc : src 0 = D.src.send x)
    (ht : ∀ j, level j < level v → tx (offset j) j = ideal D B j x)
    (hs : ∀ t j, level j < level v → tx t j = 0 ∨ ∃ y, tx t j = ideal D B j y)
    (hp : ∀ t j, ‖tx t j‖^2 ≤ (n : ℝ))
    (hz : ∀ t, ‖z t‖ ≤ R * Real.sqrt n)
    (hok : ∀ t, (x, z t) ∉ B.event H (some v)) :
    relay D B v (fun t => (sourceGain A v : ℝ) • src t +
      mix (tx t) (gain H A (2 ^ k) (1/4) v) + z t) = ideal D B v x := by
  have he (j : V) (s : Fin 6) (hd : offset j = s) (hl : level j < level v) :
      tx s j = ideal D B j x := hd ▸ ht j hl
  cases v with
  | rootA a i | rootB a i | rootX | rootY =>
    simp only [relay, ideal, sourceGain, gain, mix_zero, add_zero, hsrc, D.root_ok _ _ (hz 0)]
  | U a i =>
    simp only [sourceGain, Rat.cast_zero, zero_smul, zero_add]
    exact correctU D B a i x tx z ht hs hp hz (hok 3)
  | A a i =>
    simp only [relay, sourceGain, gain, mix_wire, Rat.cast_zero, zero_smul, zero_add,
      Rat.cast_one, one_smul, he (.rootA a i) 1 rfl (by simp [level])]
    exact congrArg (D.aBook i).send (not_ne_iff.mp (hok 1))
  | B a i =>
    simp only [relay, sourceGain, gain, mix_wire, Rat.cast_zero, zero_smul, zero_add,
      Rat.cast_one, one_smul, he (.rootB a i) 1 rfl (by simp [level])]
    exact congrArg (D.bBook i).send (not_ne_iff.mp (hok 1))
  | J =>
    simp only [relay, sourceGain, mix_J, Rat.cast_zero, zero_smul, zero_add,
      he .rootX 1 rfl (by simp [level]), he .rootY 1 rfl (by simp [level]), Rat.cast_pow, Rat.cast_ofNat]
    exact congrArg D.jBook.send (not_ne_iff.mp (hok 1))
  | Z =>
    simp only [relay, sourceGain, mix_Z, Rat.cast_zero, zero_smul, zero_add,
      he .rootX 1 rfl (by simp [level]), he .rootY 1 rfl (by simp [level]),
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact congrArg D.zBook.send (not_ne_iff.mp (hok 1))
  | E a i =>
    simp only [relay, sourceGain, gain, mix_wire, Rat.cast_zero, zero_smul, zero_add,
      he (.A a i) 2 rfl (by simp [level]), ideal, D.e_ok _ _ _ _ (hz 2)]
    rfl
  | H a i | L a i =>
    simp only [relay, sourceGain, gain, mix_add, mix_wire, Rat.cast_zero, zero_smul, zero_add,
      he (.A a i) 2 rfl (by simp [level]), he (.B a i) 2 rfl (by simp [level]), ideal,
      D.pair_ok _ _ _ _ _ (hz 2)]
  | D a i =>
    have hh (w : Space n) : halfSum w w = w := by unfold halfSum; module
    simp only [relay, sourceGain, mix_D, Rat.cast_zero, zero_smul, zero_add,
      he (.H a i) 4 rfl (by simp [level]), he (.U a i) 4 rfl (by simp [level]), ideal, hh]
    exact congrArg (D.dBook i).send (not_ne_iff.mp (hok 4))
  | F a i =>
    simp only [relay, sourceGain, gain, mix_wire, Rat.cast_zero, zero_smul, zero_add, Rat.cast_one,
      one_smul, he (.L a i) 4 rfl (by simp [level])]
    exact congrArg (D.fBook i).send (not_ne_iff.mp (hok 4))

include D B in
theorem localCoding
    (hbad : ∀ i, ((Letters.Fano.uniform Msg).prod (stdGaussian (Space n))).real
      (B.event H i) ≤ δ / 2)
    (htail : (stdGaussian (Space n)).real {z | ¬ ‖z‖ ≤ R * Real.sqrt n} ≤ δ / 2) :
    LocalCoding H A n l r u δ := by
  let tail := {z : Space n | ¬ ‖z‖ ≤ R * Real.sqrt n}
  have hm : MeasurableSet tail := (measurableSet_le measurable_norm measurable_const).compl
  refine ⟨pipeline D B, rfl, ⟨⟨ideal D B, fun i _ => B.event H i ∪ Prod.snd ⁻¹' tail,
    fun i _ => (B.measurable_event i).union (measurable_snd hm), ?_, ?_, ?_⟩⟩⟩
  · intro i _
    refine (measureReal_union_le _ _).trans ?_
    rw [measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
    exact (add_le_add (hbad i) htail).trans (by linarith)
  · intro v x src tx z hsrc _ ht hs hp hz
    exact correct D B v x src tx z hsrc ht hs hp
      (fun t => not_not.mp fun h => hz t (Or.inr h)) (fun t h => hz t (Or.inl h))
  · intro x tx z ht hz
    exact D.sink_ok x tx z (ht .Z rfl) (fun a i => ht (.D a i) rfl)
      (fun a i => ht (.F a i) rfl) (not_not.mp fun h => hz (Or.inr h))

end AnalogBooks

open AnalogBooks

private theorem unit_books {r ε : ℝ} (hr : r < d) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M α : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (a : M → α),
        Real.log (Fintype.card α : ℝ) / n ≤ r →
        ∃ L : UnitLink α n, ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
          (unitMiss L a) ≤ ε := by
  obtain ⟨N,hN⟩ := awgn_books (g := 1) (p := 1) (r := r) zero_lt_one
    (by norm_num [d] at hr ⊢; exact hr) he
  refine ⟨N, ?_⟩
  intro n hn hNn M α _ _ _ _ _ _ _ _ a ha
  obtain ⟨x,dec,hx,hm,he'⟩ := hN n hn hNn a ha
  refine ⟨⟨⟨x, by simpa using hx⟩,⟨dec,hm⟩⟩, ?_⟩
  simpa only [one_smul, unitMiss, miss, Function.comp_apply] using he'

/-- The rational auxiliary gains are fixed before the power allocation,
accuracy, component block length, and choice of core codes. -/
theorem exists_lower_input {m k : ℕ} (H : ScalarIC (Fin k)) (c : Fin k → ℝ) :
    ∃ A : Gains m (Fin k), LowerInput H A c := by
  obtain ⟨A,hA⟩ := digital_books (m := m) H
  refine ⟨A, ?_⟩
  intro p d₀ j₀ z δ hp hp' _ hd hj _ hz he
  have he' : 0 < δ / 2 := half_pos he
  obtain ⟨N₁,hN₁⟩ := noise_tail he'
  obtain ⟨N₂,hN₂⟩ := pair_books hp hp' hj hz he'
  obtain ⟨N₃,hN₃⟩ := unit_books hd he'
  refine ⟨δ/2, max N₁ (max N₂ N₃), he', ?_⟩
  intro n hn hN l r u hr hl hj' hz' v hv hcard herr
  have hf : f p ≤ d := by
    unfold f d h
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
  obtain ⟨D⟩ := hA n l r u hn (fun i => (hr i).1) (hl.trans hd.le)
    ((hz'.trans hz.le).trans hf)
  let M := PayloadMessage m k l r u
  obtain ⟨X,Y,dj,dz,hX,hY,hdj,hdz,ej,ez⟩ := hN₂ n hn (by omega)
    (fun x : M => payloadGridParity x.1) (fun x : M => x.2)
    ((payloadRate_log_card (card_payloadParity k l r)).le.trans hj')
    ((payloadRate_log_card (card_payloadBits u)).le.trans hz')
  obtain ⟨enc,dec,henc,hdec,ec⟩ :=
    ideal_core (m := m) (l := l) (u := u) (r := r) H v hv hcard
  have h1 (i) : Real.log (Fintype.card (First l r i) : ℝ) / n ≤ d₀ :=
    (payloadRate_log_card (card_payloadPair l (r i) (hr i).1).1).le.trans hl
  have h2 (i) : Real.log (Fintype.card (Second l r i) : ℝ) / n ≤ d₀ :=
    (payloadRate_log_card (card_payloadPair l (r i) (hr i).1).2).le.trans hl
  have hn3 : N₃ ≤ n := by omega
  choose L1 e1 using fun a i =>
    hN₃ n hn hn3 (fun x : M => gateA (x.1 a i)) (h1 i)
  choose L2 e2 using fun a i =>
    hN₃ n hn hn3 (fun x : M => gateB (x.1 a i)) (h2 i)
  choose L3 e3 using fun a i =>
    hN₃ n hn hn3 (fun x : M => coherent (gateA (x.1 a i)) (gateB (x.1 a i))) (h1 i)
  choose L4 e4 using fun a i =>
    hN₃ n hn hn3 (fun x : M => bypass (gateA (x.1 a i)) (gateB (x.1 a i))) (h2 i)
  let B : AnalogBooks m k n l r u := ⟨L1, L2, L3, L4, ⟨X,hX⟩, ⟨Y,hY⟩, ⟨dj,hdj⟩,
    ⟨dz,hdz⟩, fun i => ⟨enc i,henc i⟩, fun i => ⟨dec i,hdec i⟩⟩
  apply localCoding D B _ (hN₁ n (by omega))
  rintro (_ | i)
  · simpa only [event, measureReal_empty] using he'.le
  cases i with
  | A a i => exact e1 a i
  | B a i => exact e2 a i
  | J => exact ej
  | Z => exact ez
  | U a i => exact (ec a i).trans herr
  | D a i => exact e3 a i
  | F a i => exact e4 a i
  | _ => simpa only [event, measureReal_empty] using he'.le

end Networks.Parity

#print axioms Networks.Parity.exists_lower_input
