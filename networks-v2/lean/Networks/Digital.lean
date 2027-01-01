import Networks.BookAPI

/-!
# Digital broadcast books for the scalar network

All digital links use one codebook. Each transmitter embeds its labels in
the active alphabet. The extra symbol `none` denotes the zero waveform.
The side decoder removes any combination of active and silent broadcasts.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory Letters.Channel PayloadCell
open scoped Classical

namespace Digital

variable {m k n l u N : ℕ} {r : Fin k → ℕ} {R δ : ℝ} {α β κ : Type}

abbrev Sym (N : ℕ) := Option (Fin N)
local instance : MeasurableSpace (Sym N) := ⊤
local instance : MeasurableSingletonClass (Sym N) := ⟨fun _ => trivial⟩

structure Book (N n : ℕ) (δ : ℝ) where
  word : Sym N → Space n
  silent : word none = 0
  peak : ∀ i, ‖word i‖ ^ 2 ≤ (n : ℝ)
  sep : ∀ i j, i ≠ j → δ * Real.sqrt n ≤ ‖word i - word j‖

structure Label (N : ℕ) (α : Type) where
  put : α → Sym N
  get : Sym N → α
  ok : ∀ x, get (put x) = x

def label [Fintype α] [Nonempty α] (hα : Fintype.card α ≤ N) : Label N α :=
  let e := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb hα)
  let f := fun x => some (e x)
  ⟨f, Function.invFun f, Function.leftInverse_invFun
    (show Function.Injective f from fun _ _ h => e.injective (Option.some.inj h))⟩

def tx (B : Book N n δ) (L : Label N α) : Tx α n :=
  ⟨fun x => B.word (L.put x), fun _ => B.peak _⟩

def post [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (D : Rx α n) (f : α → β) : Rx β n :=
  ⟨fun y => f (D.read y), (measurable_of_finite f).comp D.meas⟩

variable (B : Book N n δ) (hn : 0 < n)
include hn in
theorem single [MeasurableSpace α] (L : Label N α) {v : ℚ}
    (hv : 0 ≤ v ∧ 2 * R < (v : ℝ) * δ) :
    ∃ D : Rx α n, ∀ x z, ‖z‖ ≤ R * Real.sqrt n →
      D.read ((v : ℝ) • (tx B L).send x + z) = x := by
  obtain ⟨d, hd, he⟩ := exists_digital_decoder B.word v _ (R * Real.sqrt n)
    (by exact_mod_cast hv.1) B.sep (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hv.2 (by positivity))
  refine ⟨post ⟨d,hd⟩ L.get, fun x z hz => ?_⟩
  exact (congrArg L.get (he (L.put x) z hz)).trans (L.ok x)

def total (s : Finset κ) (v : κ → ℚ) (x : κ → Sym N) : Space n :=
  ∑ j ∈ s, (v j : ℝ) • B.word (x j)

/-- Each active component is recovered from the same scalar observation.
The decoder can return an arbitrary symbol for indices outside the sum. -/
structure Many [Fintype κ] (s : Finset κ) (v : κ → ℚ) (R : ℝ) where
  rx : Rx (κ → Sym N) n
  ok : ∀ x z, ‖z‖ ≤ R * Real.sqrt n →
    ∀ j ∈ s, rx.read (total B s v x + z) j = x j

variable [Fintype κ] {s : Finset κ} {v : κ → ℚ}

include hn in
theorem many (h : DecodesFamily s v δ R) : Nonempty (Many B s v R) := by
  have hh (j : κ) : ∃ D : Rx (Sym N) n, j ∈ s → ∀ x z, ‖z‖ ≤ R * Real.sqrt n →
      D.read (total B s v x + z) = x j := by
    by_cases hj : j ∈ s
    · obtain ⟨d, hd, he⟩ := h hn (A := fun _ => Sym N) (fun _ => B.word)
        (fun _ => B.peak) (fun _ => B.sep) j hj
      exact ⟨⟨d,hd⟩, fun _ => he⟩
    exact ⟨⟨fun _ => none, measurable_const⟩, fun hm => (hj hm).elim⟩
  choose D hD using hh
  exact ⟨⟨⟨fun y j => (D j).read y, Measurable.of_eval (fun j => (D j).meas)⟩,
    fun x z hz j hj => hD j hj x z hz⟩⟩

variable {B} (D : Many B s v R)

def Many.remove : Rx (Space n) n :=
  ⟨fun y => y - total B s v (D.rx.read y),
    measurable_id.sub ((measurable_of_finite (total B s v)).comp D.rx.meas)⟩

theorem Many.remove_ok (x : κ → Sym N) (z : Space n) (hz : ‖z‖ ≤ R * Real.sqrt n) :
    D.remove.read (total B s v x + z) = z := by
  have he : total B s v (D.rx.read (total B s v x + z)) = total B s v x :=
    Finset.sum_congr rfl fun j hj => by rw [D.ok x z hz j hj]
  change total B s v x + z - _ = _
  rw [he, add_sub_cancel_left]

variable {H : ScalarIC (Fin k)} {A : Gains m (Fin k)}
variable (B : Book N n δ) (hg : DigitalGains H A δ R)
include hg hn

theorem pair [MeasurableSpace α] [MeasurableSpace β] (a : Fin m) (i : Fin k)
    (L : Label N α) (K : Label N β) :
    ∃ D : Rx (α × β) n, ∀ x y z, ‖z‖ ≤ R * Real.sqrt n →
      D.read ((A.AtoHL a i : ℝ) • (tx B L).send x +
        (A.BtoHL a i : ℝ) • (tx B K).send y + z) = (x, y) := by
  obtain ⟨D⟩ := many B hn (hg.localPair a i)
  refine ⟨post D.rx (fun w => (L.get (w true), K.get (w false))), fun x y z hz => ?_⟩
  let w := fun j : Bool => if j then L.put x else K.put y
  have he := D.ok w z hz
  simp only [total, Fintype.sum_bool, w, ite_true, Bool.false_eq_true, ite_false] at he
  simp only [post, tx, he true (Finset.mem_univ _), he false (Finset.mem_univ _),
    Bool.false_eq_true, ite_false, ite_true, L.ok, K.ok]

omit hg hn in
private theorem side_eq (a : Fin m) (i : Fin k) (t : Node m (Fin k) → Space n)
    (x : Sym N) (y : Fin m → Sym N) (hj : t .J = B.word x)
    (hb : ∀ b, t (.B b i) = B.word (y b)) :
    side A t a i = total B (Finset.univ.erase (some a))
      (fun j => j.elim (A.JtoU a i) (A.BtoU a i)) (fun j => j.elim x y) := by
  rw [← column_mix]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp only [Option.elim, hj, hb]

theorem store (a : Fin m) (i : Fin k) (J : Label N α) (K : Label N β)
    [MeasurableSpace α] [MeasurableSpace β] :
    ∃ D : Rx (α × ({b : Fin m // b ≠ a} → β)) n,
    ∀ x (y : Fin m → β) (t : Node m (Fin k) → Space n) z,
      t .J = (tx B J).send x → (∀ b, t (.B b i) = (tx B K).send (y b)) →
      ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
      D.read (side A t a i + z) = (x, fun b => y b.val) := by
  obtain ⟨D⟩ := many B hn (hg.column a i)
  refine ⟨post D.rx (fun w => (J.get (w none), fun b => K.get (w (some b.val)))), ?_⟩
  intro x y t z hj hb hz
  rw [side_eq B a i t (J.put x) (fun b => K.put (y b)) hj hb]
  let w := fun j : Option (Fin m) => j.elim (J.put x) fun b => K.put (y b)
  apply Prod.ext
  · exact (congrArg J.get (D.ok w z hz none (by simp))).trans (J.ok x)
  · funext b
    exact (congrArg K.get (D.ok w z hz (some b.val) (by simp [b.property]))).trans (K.ok _)

omit hg hn in
private theorem symbol (L : Label N α) (w : Space n)
    (hw : w = 0 ∨ ∃ x, w = (tx B L).send x) : ∃ t, w = B.word t := by
  rcases hw with rfl | ⟨x,hx⟩
  · exact ⟨none, B.silent.symm⟩
  exact ⟨L.put x, hx⟩

/-- At U the residual contains the core waveform and the physical noise.
Subtracting the digital signals recovers this entire residual exactly. -/
theorem peel (a : Fin m) (i : Fin k) (J : Label N α) (K : Label N β) :
    ∃ D : Rx (Space n) n, ∀ (t : Node m (Fin k) → Space n) z,
      (t .J = 0 ∨ ∃ x, t .J = (tx B J).send x) →
      (∀ b, t (.B b i) = 0 ∨ ∃ y, t (.B b i) = (tx B K).send y) →
      ‖z‖ ≤ coreRadius H i R * Real.sqrt n → D.read (side A t a i + z) = z := by
  obtain ⟨D⟩ := many B hn (hg.column a i)
  refine ⟨D.remove, ?_⟩
  intro t z hj hb hz
  obtain ⟨x,hx⟩ := symbol B J _ hj
  choose y hy using fun b => symbol B K _ (hb b)
  rw [side_eq B a i t x y hx hy]
  exact D.remove_ok _ z hz

theorem sink (L : (i : Fin k) → Label N (First l r i))
    (K : (i : Fin k) → Label N (Second l r i)) (Z : Label N (PayloadBits u)) :
    ∃ D : Rx (PayloadMessage m k l r u) n,
    ∀ x (t : Node m (Fin k) → Space n) z,
      t .Z = (tx B Z).send x.2 →
      (∀ a i, t (.D a i) = (tx B (L i)).send (coherent (gateA (x.1 a i)) (gateB (x.1 a i)))) →
      (∀ a i, t (.F a i) = (tx B (K i)).send (bypass (gateA (x.1 a i)) (gateB (x.1 a i)))) →
      ‖z‖ ≤ R * Real.sqrt n → D.read (mix t (sinkGain A) + z) = x := by
  obtain ⟨D⟩ := many B hn hg.sink
  let out := fun w : Option (Bool × Fin m × Fin k) → Sym N =>
    decodePayloadMessage (m := m) (k := k) (total := l) (core := r)
      (fun a i => (L i).get (w (some (true, a, i))))
      (fun a i => (K i).get (w (some (false, a, i)))) (Z.get (w none))
  refine ⟨post D.rx out, ?_⟩
  intro x t z hz ht hf hnz
  let w := fun j : Option (Bool × Fin m × Fin k) => j.elim (Z.put x.2) fun v =>
    let c := x.1 v.2.1 v.2.2
    if v.1 then (L v.2.2).put (coherent (gateA c) (gateB c))
    else (K v.2.2).put (bypass (gateA c) (gateB c))
  have he : mix t (sinkGain A) = total B Finset.univ
      (fun j : Option (Bool × Fin m × Fin k) => j.elim A.ZtoSink fun v =>
        if v.1 then A.DtoSink v.2.1 v.2.2 else A.FtoSink v.2.1 v.2.2) w := by
    rw [← sink_mix]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with _ | ⟨b, a, i⟩
    · rw [show (none : Option (Bool × Fin m × Fin k)).elim (Node.Z : Node m (Fin k))
        (fun v => if v.1 then .D v.2.1 v.2.2 else .F v.2.1 v.2.2) = .Z from rfl, hz]
      rfl
    cases b <;> simp only [w, Option.elim, ite_true, Bool.false_eq_true, ite_false, ht, hf, tx]
  rw [he]
  have hw : D.rx.read _ = w := funext fun j => D.ok w z hnz j (Finset.mem_univ _)
  refine (congrArg out hw).trans ?_
  apply Prod.ext
  · funext a i
    simp only [out, decodePayloadMessage, w, Option.elim, ite_true, Bool.false_eq_true,
      ite_false, (L i).ok, (K i).ok, decode_coherent_bypass]
  exact Z.ok _

include B in
theorem assemble (S : Label N (PayloadMessage m k l r u))
    (L : (i : Fin k) → Label N (First l r i)) (K : (i : Fin k) → Label N (Second l r i))
    (J : Label N (PayloadParity k l r)) (Z : Label N (PayloadBits u)) :
    Nonempty (DigitalBooks H A n l r u R) := by
  obtain ⟨root, hr⟩ := single B hn S hg.source
  choose E he using fun a i => single B hn (L i) (hg.core a i)
  choose P hp using fun a i => pair hn B hg a i (L i) (K i)
  choose W hw using fun a i => store hn B hg a i J (K i)
  choose U hu using fun a i => peel hn B hg a i J (K i)
  obtain ⟨sink, hs⟩ := sink hn B hg L K Z
  exact ⟨⟨tx B S, fun i => tx B (L i), fun i => tx B (K i), tx B J,
    fun i => tx B (L i), fun i => tx B (K i), tx B Z, root, E, P, W, U, sink,
    hr, he, hp, hw, hu, hs⟩⟩

omit hg hn

/-- All active labels fit in a common alphabet of at most this many bits
per use, even before taking advantage of the factor one half in d. -/
def width (m k : ℕ) := 2 * m * k + k + 1

def gap (w : ℕ) : ℝ := 1 / (4 * 2 ^ w)

theorem gap_pos (w : ℕ) : 0 < gap w := by unfold gap; positivity

theorem packed (w : ℕ) (hn : 0 < n) :
    Nonempty (Book (2 ^ (w * n)) n (gap w)) := by
  let M := (2 : ℝ) ^ w
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hMn : 1 ≤ M ^ n := one_le_pow₀ hM
  have hn₂ : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hsz : ((Fintype.card (Fin (2 ^ (w * n))) : ℝ) + 1) * (2 * gap w) ^ n ≤ 1 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    have hb : M ^ n + 1 ≤ 2 ^ n * M ^ n := by
      linarith [mul_le_mul_of_nonneg_right hn₂ (le_trans zero_le_one hMn)]
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg
      (mul_nonneg (by norm_num) (gap_pos w).le) n)).trans ?_
    rw [← mul_pow, ← mul_pow]
    have he : 2 * M * (2 * gap w) = 1 := by
      unfold M gap
      field_simp
      ring
    rw [he, one_pow]
  obtain ⟨book, hz, hp, hs⟩ := exists_silent_book (gap_pos w) hsz
  exact ⟨⟨book,hz,hp,hs⟩⟩

theorem length_le (hn : 0 < n) (hl : payloadRate n l ≤ d) : l ≤ n := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold payloadRate d at hl
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))] at hl
  have hh : (l : ℝ) ≤ n := by
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht.le]
  exact_mod_cast hh

theorem labels (m : ℕ) (hl : l ≤ n) (hu : u ≤ n) (hr : ∀ i, r i ≤ l)
    (B : Book (2 ^ (width m k * n)) n δ) (hn : 0 < n)
    {A : Gains m (Fin k)} (hg : DigitalGains H A δ R) :
    Nonempty (DigitalBooks H A n l r u R) := by
  have hw : width m k * n = 2 * m * k * n + k * n + n := by
    unfold width
    ring
  have ha : l ≤ width m k * n := by omega
  have hb : ∑ i, (l - r i) ≤ k * n := by
    calc
      _ ≤ ∑ _ : Fin k, n := Finset.sum_le_sum (fun i _ => (Nat.sub_le _ _).trans hl)
      _ = k * n := by simp
  have hs : 2 * m * k * l + u ≤ width m k * n := by
    have := Nat.mul_le_mul_left (2 * m * k) hl
    omega
  refine assemble (B := B) hn hg (label ?_) (fun i => label ?_) (fun i => label ?_)
    (label ?_) (label ?_)
  · rw [card_payloadMessage _ _ _ _ _ hr]
    exact Nat.pow_le_pow_right (by decide) hs
  · rw [(card_payloadPair l (r i) (hr i)).1]
    exact Nat.pow_le_pow_right (by decide) ha
  · rw [(card_payloadPair l (r i) (hr i)).2]
    exact Nat.pow_le_pow_right (by decide) ha
  · rw [card_payloadParity]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [card_payloadBits]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Digital

/-- All digital links have fixed rational gains. The choice precedes the
block length, the rate allocation, and the number of active blocks. -/
theorem digital_books {m k : ℕ} (H : ScalarIC (Fin k)) :
    ∃ A : Gains m (Fin k), ∀ (n l : ℕ) (r : Fin k → ℕ) (u : ℕ), 0 < n →
      (∀ i, r i ≤ l) → payloadRate n l ≤ d → payloadRate n u ≤ d →
      Nonempty (DigitalBooks H A n l r u 2) := by
  obtain ⟨A, hg⟩ := exists_digital_gains H m (R := 2) (Digital.gap_pos (Digital.width m k))
  refine ⟨A, ?_⟩
  intro n l r u hn hr hl hu
  obtain ⟨B⟩ := Digital.packed (Digital.width m k) hn
  exact Digital.labels m (Digital.length_le hn hl) (Digital.length_le hn hu) hr B hn hg

end Networks.Parity

#print axioms Networks.Parity.digital_books
