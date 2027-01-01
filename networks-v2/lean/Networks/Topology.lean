import Networks.RelayModel
import Networks.CoreModel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Module

/-!
# Scalar realization of the parity network

The row index is a copy of the core. The column index is a user of the
core. A gate has a single receiver, and its one transmitted word is shared
by all its outgoing links. A receiver at U has just one noise vector, which
remains in the core observation after subtraction of the broadcasts.
-/

noncomputable section

namespace Networks.Parity

open Letters.Channel
open scoped Classical

/-- All the relay terminals. The source and sink are separate terminals
of `RelayChannel`. In particular X and Y are two distinct scalar relays. -/
inductive Node (m : ℕ) (ι : Type) where
  | rootA (a : Fin m) (i : ι)
  | rootB (a : Fin m) (i : ι)
  | rootX
  | rootY
  | A (a : Fin m) (i : ι)
  | B (a : Fin m) (i : ι)
  | J
  | Z
  | E (a : Fin m) (i : ι)
  | H (a : Fin m) (i : ι)
  | L (a : Fin m) (i : ι)
  | U (a : Fin m) (i : ι)
  | D (a : Fin m) (i : ι)
  | F (a : Fin m) (i : ι)
  deriving Fintype, DecidableEq

/-- Auxiliary links for the digital messages. The B-to-U gain is indexed
by the receiving row, column and sending row, in that order. -/
structure Gains (m : ℕ) (ι : Type) where
  source : ℚ
  AtoE : Fin m → ι → ℚ
  AtoHL : Fin m → ι → ℚ
  BtoHL : Fin m → ι → ℚ
  JtoU : Fin m → ι → ℚ
  BtoU : Fin m → ι → Fin m → ℚ
  DtoSink : Fin m → ι → ℚ
  FtoSink : Fin m → ι → ℚ
  ZtoSink : ℚ

variable {m n : ℕ} {ι : Type}

def level : Node m ι → ℕ
  | .rootA .. | .rootB .. | .rootX | .rootY => 0
  | .A .. | .B .. | .J | .Z => 1
  | .E .. | .H .. | .L .. => 2
  | .U .. => 3
  | .D .. | .F .. => 4

/-- A single nonzero entry in a gain row. -/
def wire (v : Node m ι) (r : ℚ) (u : Node m ι) : ℚ :=
  if u = v then r else 0

def sourceGain (G : Gains m ι) : Node m ι → ℚ
  | .rootA .. | .rootB .. | .rootX | .rootY => G.source
  | _ => 0

variable [Fintype ι] (H : ScalarIC ι) (G : Gains m ι) (g h : ℚ)

/-- Each row specifies one scalar receiver. The B signal from the same
cell is deliberately absent at U. -/
def gain : Node m ι → Node m ι → ℚ
  | .rootA .. | .rootB .. | .rootX | .rootY => 0
  | .A a i => wire (.rootA a i) 1
  | .B a i => wire (.rootB a i) 1
  | .J => wire .rootX (g/2) + wire .rootY (g/2)
  | .Z => wire .rootX (h/2) + wire .rootY (-(h/2))
  | .E a i => wire (.A a i) (G.AtoE a i)
  | .H a i | .L a i => wire (.A a i) (G.AtoHL a i) + wire (.B a i) (G.BtoHL a i)
  | .U a i => (∑ j, wire (.E a j) (H.gain i j)) + wire .J (G.JtoU a i) +
      ∑ b ∈ Finset.univ.erase a, wire (.B b i) (G.BtoU a i b)
  | .D a i => wire (.H a i) (1/2) + wire (.U a i) (1/2)
  | .F a i => wire (.L a i) 1

def sinkGain : Node m ι → ℚ :=
  wire .Z G.ZtoSink + (∑ a, ∑ i, wire (.D a i) (G.DtoSink a i)) +
    ∑ a, ∑ i, wire (.F a i) (G.FtoSink a i)

theorem acyclic (v u : Node m ι) (he : gain H G g h v u ≠ 0) : level u < level v := by
  by_contra hb
  have hz (x : Node m ι) (r : ℚ) (hx : level x < level v) : wire x r u = 0 :=
    ite_eq_right (show u ≠ x from fun hu => hb (hu.symm ▸ hx))
  apply he
  have add0 {a b : ℚ} (ha : a = 0) (hb : b = 0) : a + b = 0 := by rw [ha, hb, add_zero]
  cases v <;> simp only [gain, Pi.zero_apply, Pi.add_apply, Finset.sum_apply]
  all_goals
    repeat' first | apply add0 | apply Finset.sum_eq_zero; intro _ _ | apply hz
    all_goals norm_num [level]

/-- The physical network has one source waveform, one waveform per relay
and a single noisy observation at the sink. -/
def channel : RelayChannel (Node m ι) where
  source := sourceGain G
  gain := gain H G g h
  sink := sinkGain G
  level := level
  acyclic := acyclic H G g h

/-- Sum and difference variables at the two scalar gates. -/
def halfSum (x y : Space n) : Space n := (1/2 : ℝ) • (x + y)

def halfDiff (x y : Space n) : Space n := (1/2 : ℝ) • (x - y)

theorem half_energy (x y : Space n) :
    ‖halfSum x y‖ ^ 2 + ‖halfDiff x y‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  simp only [halfSum, halfDiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith [parallelogram_law_with_norm ℝ x y]

theorem half_budget {x y : Space n} (hx : ‖x‖ ^ 2 ≤ (n : ℝ)) (hy : ‖y‖ ^ 2 ≤ (n : ℝ)) :
    ‖halfSum x y‖ ^ 2 + ‖halfDiff x y‖ ^ 2 ≤ (n : ℝ) := by
  rw [half_energy]
  linarith

@[simp] theorem halfSum_encode (p q : Space n) : halfSum (p + q) (p - q) = p := by
  unfold halfSum
  module

@[simp] theorem halfDiff_encode (p q : Space n) : halfDiff (p + q) (p - q) = q := by
  unfold halfDiff
  module

section Signals

variable (x : Node m ι → Space n)

/-- Evaluate a rational gain row on a family of candidate transmission words. -/
def mix (r : Node m ι → ℚ) : Space n := ∑ u, (r u : ℝ) • x u

theorem mix_add (r s : Node m ι → ℚ) : mix x (r + s) = mix x r + mix x s := by
  simp [mix, add_smul, Finset.sum_add_distrib]

theorem mix_sum {κ : Type} (S : Finset κ) (r : κ → Node m ι → ℚ) :
    mix x (∑ i ∈ S, r i) = ∑ i ∈ S, mix x (r i) := by
  simp only [mix, Finset.sum_apply, Rat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem mix_wire (v : Node m ι) (q : ℚ) : mix x (wire v q) = (q : ℝ) • x v := by
  unfold mix wire
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem mix_zero : mix x 0 = 0 := by simp [mix]

theorem mix_J :
    mix x (gain H G g h .J) = (g : ℝ) • halfSum (x .rootX) (x .rootY) := by
  simp only [gain, mix_add, mix_wire, halfSum, Rat.cast_div, Rat.cast_ofNat]
  module

theorem mix_Z :
    mix x (gain H G g h .Z) = (h : ℝ) • halfDiff (x .rootX) (x .rootY) := by
  simp only [gain, mix_add, mix_wire, halfDiff, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
  module

theorem mix_D (a : Fin m) (i : ι) :
    mix x (gain H G g h (.D a i)) = halfSum (x (.H a i)) (x (.U a i)) := by
  simp [gain, mix_add, mix_wire, halfSum, smul_add]

/-- Side broadcasts heard at U. Each B relay contributes to every other
row in its own column and has one transmitted word for all receivers. -/
def side (a : Fin m) (i : ι) : Space n :=
  (G.JtoU a i : ℝ) • x .J +
    ∑ b ∈ Finset.univ.erase a, (G.BtoU a i b : ℝ) • x (.B b i)

theorem mix_U (a : Fin m) (i : ι) :
    mix x (gain H G g h (.U a i)) =
      H.signal (fun j => x (.E a j)) i + side G x a i := by
  simp only [gain, mix_add, mix_sum, mix_wire, ScalarIC.signal, side, add_assoc]

theorem mix_sink :
    mix x (sinkGain G) = (G.ZtoSink : ℝ) • x .Z +
      (∑ a, ∑ i, (G.DtoSink a i : ℝ) • x (.D a i)) +
        ∑ a, ∑ i, (G.FtoSink a i : ℝ) • x (.F a i) := by
  simp only [sinkGain, mix_add, mix_sum, mix_wire]

end Signals

section Physical

variable (c : RelayCode (Node m ι) n) (w : c.Base)
local notation "net" => channel H G g h
local notation "tx" => (fun u => RelayChannel.transmit net c u w)

theorem observed_eq (v : Node m ι) :
    (net).observed c v w = (sourceGain G v : ℝ) • c.send w.1 +
      mix tx (gain H G g h v) + w.2 v := rfl

theorem observed_rootA (a : Fin m) (i : ι) :
    (net).observed c (.rootA a i) w = (G.source : ℝ) • c.send w.1 + w.2 (.rootA a i) := by
  simp [observed_eq, sourceGain, gain, mix_zero]

theorem observed_rootB (a : Fin m) (i : ι) :
    (net).observed c (.rootB a i) w = (G.source : ℝ) • c.send w.1 + w.2 (.rootB a i) := by
  simp [observed_eq, sourceGain, gain, mix_zero]

theorem observed_rootX :
    (net).observed c .rootX w = (G.source : ℝ) • c.send w.1 + w.2 .rootX := by
  simp [observed_eq, sourceGain, gain, mix_zero]

theorem observed_rootY :
    (net).observed c .rootY w = (G.source : ℝ) • c.send w.1 + w.2 .rootY := by
  simp [observed_eq, sourceGain, gain, mix_zero]

theorem observed_A (a : Fin m) (i : ι) :
    (net).observed c (.A a i) w = tx (.rootA a i) + w.2 (.A a i) := by
  simp [observed_eq, sourceGain, gain, mix_wire]

theorem observed_B (a : Fin m) (i : ι) :
    (net).observed c (.B a i) w = tx (.rootB a i) + w.2 (.B a i) := by
  simp [observed_eq, sourceGain, gain, mix_wire]

theorem observed_J :
    (net).observed c .J w = (g : ℝ) • halfSum (tx .rootX) (tx .rootY) + w.2 .J := by
  simp [observed_eq, sourceGain, mix_J]

theorem observed_Z :
    (net).observed c .Z w = (h : ℝ) • halfDiff (tx .rootX) (tx .rootY) + w.2 .Z := by
  simp [observed_eq, sourceGain, mix_Z]

theorem observed_E (a : Fin m) (i : ι) :
    (net).observed c (.E a i) w = (G.AtoE a i : ℝ) • tx (.A a i) + w.2 (.E a i) := by
  simp [observed_eq, sourceGain, gain, mix_wire]

theorem observed_H (a : Fin m) (i : ι) :
    (net).observed c (.H a i) w = (G.AtoHL a i : ℝ) • tx (.A a i) +
      (G.BtoHL a i : ℝ) • tx (.B a i) + w.2 (.H a i) := by
  simp [observed_eq, sourceGain, gain, mix_add, mix_wire]

theorem observed_L (a : Fin m) (i : ι) :
    (net).observed c (.L a i) w = (G.AtoHL a i : ℝ) • tx (.A a i) +
      (G.BtoHL a i : ℝ) • tx (.B a i) + w.2 (.L a i) := by
  simp [observed_eq, sourceGain, gain, mix_add, mix_wire]

theorem observed_D (a : Fin m) (i : ι) :
    (net).observed c (.D a i) w = halfSum (tx (.H a i)) (tx (.U a i)) + w.2 (.D a i) := by
  simp [observed_eq, sourceGain, mix_D]

theorem observed_F (a : Fin m) (i : ι) :
    (net).observed c (.F a i) w = tx (.L a i) + w.2 (.F a i) := by
  simp [observed_eq, sourceGain, gain, mix_wire]

/-- At U the signal from the core and the local noise give exactly the
ordinary noisy core output. -/
theorem observed_U (a : Fin m) (i : ι) :
    (net).observed c (.U a i) w =
      H.signal (fun j => tx (.E a j)) i + w.2 (.U a i) + side G tx a i := by
  rw [observed_eq, mix_U]
  simp only [sourceGain, Rat.cast_zero, zero_smul, zero_add]
  exact add_right_comm _ _ _

theorem subtract_side (a : Fin m) (i : ι) :
    (net).observed c (.U a i) w - side G tx a i =
      H.signal (fun j => tx (.E a j)) i + w.2 (.U a i) := by
  rw [observed_U, add_sub_cancel_right]

theorem signal_eq :
    (net).signal c w = (G.ZtoSink : ℝ) • tx .Z +
      (∑ a, ∑ i, (G.DtoSink a i : ℝ) • tx (.D a i)) +
        ∑ a, ∑ i, (G.FtoSink a i : ℝ) • tx (.F a i) :=
  mix_sink G tx

theorem received_eq (s : c.Sample) :
    (net).received c s = (G.ZtoSink : ℝ) • (net).transmit c .Z s.1 +
      (∑ a, ∑ i, (G.DtoSink a i : ℝ) • (net).transmit c (.D a i) s.1) +
        (∑ a, ∑ i, (G.FtoSink a i : ℝ) • (net).transmit c (.F a i) s.1) + s.2 := by
  rw [RelayChannel.received, signal_eq]

end Physical

section Digital

open MeasureTheory Metric

/-- Fewer than δ⁻ⁿ closed balls of radius δ cannot cover the unit ball. -/
private theorem next_word (s : Finset (Space n)) {δ : ℝ} (hd : 0 < δ)
    (hs : (s.card : ℝ) * δ ^ n < 1) :
    ∃ x : Space n, ‖x‖ ≤ 1 ∧ ∀ y ∈ s, δ < dist x y := by
  by_contra! h
  have hc : closedBall (0 : Space n) 1 ⊆ ⋃ y ∈ s, closedBall y δ := by
    intro x hx
    obtain ⟨y, hy, hx'⟩ := h x (by simpa using hx)
    exact Set.mem_biUnion hy (mem_closedBall.mpr hx')
  have hf : volume (⋃ y ∈ s, closedBall y δ) < ⊤ :=
    measure_biUnion_lt_top s.finite_toSet (fun _ _ => measure_closedBall_lt_top)
  have he := (measureReal_mono hc hf.ne).trans
    (measureReal_biUnion_finset_le s (fun y => closedBall y δ))
  have hv : 0 < volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne
  simp only [Measure.addHaar_real_closedBall _ _ hd.le,
    Measure.addHaar_real_closedBall _ _ (by norm_num : (0 : ℝ) ≤ 1),
    Space, finrank_euclideanSpace_fin, one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] at he
  apply (mul_lt_mul_of_pos_right hs hv).not_ge
  rw [one_mul, mul_assoc]
  exact he

private theorem unit_packing (k : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hs : (k : ℝ) * δ ^ n ≤ 1) :
    ∃ s : Finset (Space n), s.card = k ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ < dist x y := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    have hk : (k : ℝ) * δ ^ n < 1 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast k.lt_succ_self)
        (pow_pos hd _)) hs
    obtain ⟨s, hs', hb, he⟩ := ih hk.le
    obtain ⟨x, hx, hx'⟩ := next_word s hd (by rwa [hs'])
    have hx0 : x ∉ s := fun hx0 => by simpa [hd.not_gt] using hx' x hx0
    refine ⟨insert x s, by rw [Finset.card_insert_of_notMem hx0, hs'], ?_, ?_⟩
    · simpa [hx] using hb
    · intro a ha0 b hb0 hab
      rcases Finset.mem_insert.mp ha0 with rfl | ha <;>
        rcases Finset.mem_insert.mp hb0 with rfl | hB
      · exact False.elim (hab rfl)
      · exact hx' _ hB
      · rw [dist_comm]
        exact hx' _ ha
      · exact he _ ha _ hB hab

/-- Volume packing in dimension n gives one codeword per label with
separation proportional to the block radius. -/
theorem exists_separated_book {A : Type} [Fintype A] {δ : ℝ} (hd : 0 < δ)
    (hs : (Fintype.card A : ℝ) * δ ^ n ≤ 1) :
    ∃ book : A → Space n, (∀ i, ‖book i‖ ^ 2 ≤ (n : ℝ)) ∧
      ∀ i j, i ≠ j → δ * Real.sqrt n ≤ ‖book i - book j‖ := by
  obtain ⟨s, hc, hb, he⟩ := unit_packing (Fintype.card A) hd hs
  let e : A ≃ ↥s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  refine ⟨fun i => Real.sqrt n • (e i).val, ?_, ?_⟩
  · intro i
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hb _ (e i).property))
  · intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hdist := he _ (e i).property _ (e j).property hne
    rw [dist_eq_norm] at hdist
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm δ]
    exact mul_le_mul_of_nonneg_left hdist.le (Real.sqrt_nonneg _)

/-- A separated finite codebook can be decoded in the presence of arbitrary
bounded interference. The decoder tests closed balls and uses a fixed
fallback if they are all missed. No independence of the words is needed. -/
theorem exists_digital_decoder {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (book : A → Space n) (r δ R : ℝ) (hr : 0 ≤ r)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖book i - book j‖)
    (hdom : 2 * R < r * δ) :
    ∃ decode : Space n → A, Measurable decode ∧
      ∀ i z, ‖z‖ ≤ R → decode (r • book i + z) = i := by
  let test : Space n → A → Bool := fun y i => if ‖y - r • book i‖ ≤ R then true else false
  let select : (A → Bool) → A := fun f =>
    if h : ∃ i, f i = true then h.choose else Classical.arbitrary A
  have hm : Measurable test := by
    refine Measurable.of_eval fun i => ?_
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  refine ⟨select ∘ test, (measurable_of_finite select).comp hm, ?_⟩
  intro i z hz
  let y := r • book i + z
  have hy : ‖y - r • book i‖ ≤ R := by simpa [y] using hz
  have he : ∃ j, test y j = true := ⟨i, by simp [test, hy]⟩
  have hs : test y (select (test y)) = true := by
    unfold select
    rw [dite_eq_left he]
    exact he.choose_spec
  let j := select (test y)
  have hj : ‖y - r • book j‖ ≤ R := by simpa [test, j] using hs
  change j = i
  by_contra hji
  have hdist : ‖r • book j - r • book i‖ ≤ 2 * R := by
    have ht := dist_triangle (r • book j) y (r • book i)
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (r • book j) y] at ht
    linarith
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr] at hdist
  exact hdom.not_ge ((mul_le_mul_of_nonneg_left (hsep j i hji) hr).trans hdist)

/-- Any strictly positive separation admits a rational gain large enough
to overcome all weaker links and a fixed noise allowance. -/
theorem exists_digital_gain {δ R : ℝ} (hδ : 0 < δ) :
    ∃ r : ℚ, 0 ≤ r ∧ 2 * R < (r : ℝ) * δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * R / δ)
  exact ⟨k, Nat.cast_nonneg _, by simpa using (div_lt_iff₀ hδ).mp hk⟩


/-- The transmitter can use one book for every consumer. At each consumer
the gain requirement depends only on the relative separation and residual
radius. In particular it is independent of the block length. -/
theorem digital_broadcast {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hs : (Fintype.card A : ℝ) * δ ^ n ≤ 1) :
    ∃ book : A → Space n, (∀ i, ‖book i‖ ^ 2 ≤ (n : ℝ)) ∧
      ∀ (r : ℚ) (R : ℝ), 0 ≤ r → 2 * R < (r : ℝ) * δ →
        ∃ decode : Space n → A, Measurable decode ∧
          ∀ i z, ‖z‖ ≤ R * Real.sqrt n → decode ((r : ℝ) • book i + z) = i := by
  obtain ⟨book, hb, hsep⟩ := exists_separated_book hd hs
  refine ⟨book, hb, fun r R hr hdom => exists_digital_decoder
    book r _ _ (by exact_mod_cast hr) hsep ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hdom (by positivity)

/-- The extra symbol `none` is exactly the zero word. This lets a receiver
subtract broadcasts during startup and flush, when a concurrent payload
may be absent. Translation and halving preserve a uniform separation. -/
theorem exists_silent_book {A : Type} [Fintype A] {δ : ℝ} (hd : 0 < δ)
    (hs : ((Fintype.card A : ℝ) + 1) * (2 * δ) ^ n ≤ 1) :
    ∃ book : Option A → Space n, book none = 0 ∧ (∀ i, ‖book i‖ ^ 2 ≤ (n : ℝ)) ∧
      ∀ i j, i ≠ j → δ * Real.sqrt n ≤ ‖book i - book j‖ := by
  obtain ⟨book, hb, hsep⟩ := exists_separated_book (A := Option A) (n := n)
    (show 0 < 2 * δ by positivity) (by simpa using hs)
  refine ⟨fun i => halfDiff (book i) (book none), by simp [halfDiff], ?_, ?_⟩
  · intro i
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (half_budget (hb i) (hb none))
  · intro i j hij
    dsimp only [halfDiff]
    rw [← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [hsep i j hij]

/-- Enforce the word ceiling locally, even if the two root decoders have
made different decisions about the source payload. -/
def clip (x : Space n) : Space n := if ‖x‖ ^ 2 ≤ (n : ℝ) then x else 0

theorem clip_energy (x : Space n) : ‖clip x‖ ^ 2 ≤ (n : ℝ) := by
  unfold clip
  split
  · assumption
  · simp

theorem clip_measurable : Measurable (clip (n := n)) :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_id measurable_const

theorem clip_correct (p q : Space n) (hp : ‖p + q‖ ^ 2 ≤ (n : ℝ))
    (hm : ‖p - q‖ ^ 2 ≤ (n : ℝ)) :
    halfSum (clip (p + q)) (clip (p - q)) = p ∧
    halfDiff (clip (p + q)) (clip (p - q)) = q := by
  simp [clip, hp, hm]

end Digital

section MultipleAccess

variable {κ : Type}

def superpose (s : Finset κ) (r : κ → ℚ) {A : κ → Type}
    (book : (i : κ) → A i → Space n) (a : (i : κ) → A i) : Space n :=
  ∑ i ∈ s, (r i : ℝ) • book i (a i)

theorem superpose_norm (s : Finset κ) (r : κ → ℚ) {A : κ → Type}
    (book : (i : κ) → A i → Space n) (a : (i : κ) → A i)
    (hb : ∀ i j, ‖book i j‖ ^ 2 ≤ (n : ℝ)) :
    ‖superpose s r book a‖ ≤ (∑ j ∈ s, |(r j : ℝ)|) * Real.sqrt n := by
  unfold superpose
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hb i (a i))) (abs_nonneg _)

/-- The gains are fixed first. A decoder may then depend on the block length
and books, including the books used for the other simultaneous broadcasts. -/
def DecodesFamily (s : Finset κ) (r : κ → ℚ) (δ R : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {A : κ → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (book : (i : κ) → A i → Space n),
    (∀ i j, ‖book i j‖ ^ 2 ≤ (n : ℝ)) →
    (∀ i j k, j ≠ k → δ * Real.sqrt n ≤ ‖book i j - book i k‖) →
    ∀ i ∈ s, ∃ decode : Space n → A i, Measurable decode ∧
      ∀ a z, ‖z‖ ≤ R * Real.sqrt n → decode (superpose s r book a + z) = a i

/-- Successive decoding and subtraction for arbitrary alphabets on a
finite set of links, with one rational gain per link. The residual may
depend on every transmitted index. -/
theorem digital_mac (s : Finset κ) {δ R : ℝ} (hd : 0 < δ) :
    ∃ r : κ → ℚ, (∀ i, 0 ≤ r i) ∧ DecodesFamily s r δ R := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_⟩
    intro n hn A _ _ _ _ book hb hsep i hi
    simp at hi
  | @insert i s hi ih =>
    obtain ⟨r, hr, hdec⟩ := ih
    let B := ∑ j ∈ s, |(r j : ℝ)|
    obtain ⟨t, ht, hdom⟩ := exists_digital_gain (R := B + R) hd
    let r' := Function.update r i t
    refine ⟨r', ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [r', hj] using ht
      · simpa [r', hj] using hr j
    intro n hn A _ _ _ _ book hb hsep j hj
    have hsplit (a : (i : κ) → A i) :
        superpose (insert i s) r' book a =
          (t : ℝ) • book i (a i) + superpose s r book a := by
      unfold superpose
      rw [Finset.sum_insert hi, show r' i = t from Function.update_self ..]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [r', show k ≠ i by rintro rfl; contradiction]
    obtain ⟨first, hm, hf⟩ := exists_digital_decoder (book i) t _
      ((B + R) * Real.sqrt n) (by exact_mod_cast ht) (hsep i) (by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hdom (by positivity))
    have hfirst (a : (i : κ) → A i) (z : Space n) (hz : ‖z‖ ≤ R * Real.sqrt n) :
        first (superpose (insert i s) r' book a + z) = a i := by
      rw [hsplit, add_assoc]
      apply hf
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (superpose_norm s r book a hb) hz)
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨first, hm, hfirst⟩
    obtain ⟨later, hl, hgood⟩ := hdec hn book hb hsep j hj
    refine ⟨fun y => later (y - (t : ℝ) • book i (first y)), ?_, ?_⟩
    · have hbook : Measurable (book i) := measurable_of_finite _
      exact hl.comp (measurable_id.sub ((hbook.comp hm).const_smul (t : ℝ)))
    intro a z hz
    dsimp only
    rw [hfirst a z hz, hsplit, add_assoc, add_sub_cancel_left]
    exact hgood a z hz

end MultipleAccess

/-- The worst-case normalized residual radius at U on the noise event
with radius R times the block radius. -/
def coreRadius (H : ScalarIC ι) (i : ι) (R : ℝ) : ℝ :=
  (∑ j, |(H.gain i j : ℝ)|) + R

theorem core_residual (i : ι) (x : ι → Space n) (z : Space n) {R : ℝ}
    (hx : ∀ j, ‖x j‖ ^ 2 ≤ (n : ℝ)) (hz : ‖z‖ ≤ R * Real.sqrt n) :
    ‖H.signal x i + z‖ ≤ coreRadius H i R * Real.sqrt n := by
  rw [coreRadius, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hz)
  exact superpose_norm Finset.univ (H.gain i) (A := fun _ => Unit)
    (fun j _ => x j) (fun _ => ()) (fun j _ => hx j)

/-- Digital links, indexed by their actual senders. At H and L the two
indices are A and B. At U, none denotes J and some b denotes B from row b.
At the sink, none denotes Z and the Boolean chooses D or F. -/
structure DigitalGains (δ R : ℝ) : Prop where
  source : 0 ≤ G.source ∧ 2 * R < (G.source : ℝ) * δ
  core : ∀ a i, 0 ≤ G.AtoE a i ∧ 2 * R < (G.AtoE a i : ℝ) * δ
  localPair : ∀ a i, DecodesFamily Finset.univ
    (fun j : Bool => if j then G.AtoHL a i else G.BtoHL a i) δ R
  column : ∀ a i, DecodesFamily (Finset.univ.erase (some a))
    (fun j : Option (Fin m) => j.elim (G.JtoU a i) (G.BtoU a i)) δ (coreRadius H i R)
  sink : DecodesFamily Finset.univ
    (fun j : Option (Bool × Fin m × ι) => j.elim G.ZtoSink fun t =>
      if t.1 then G.DtoSink t.2.1 t.2.2 else G.FtoSink t.2.1 t.2.2) δ R

/-- All digital gains can be fixed simultaneously, before choosing a
block length, the books, or the number of blocks in the pipeline. -/
theorem exists_digital_gains (m : ℕ) {δ R : ℝ} (hd : 0 < δ) :
    ∃ G : Gains m ι, DigitalGains H G δ R := by
  obtain ⟨r, hr, hdom⟩ := exists_digital_gain (R := R) hd
  obtain ⟨l, _, hl⟩ := digital_mac (Finset.univ : Finset Bool) (R := R) hd
  have hc (a : Fin m) (i : ι) := digital_mac (Finset.univ.erase (some a))
    (R := coreRadius H i R) hd
  choose u _ hu using hc
  obtain ⟨s, _, hs⟩ := digital_mac (Finset.univ : Finset (Option (Bool × Fin m × ι)))
    (R := R) hd
  let G : Gains m ι := ⟨r, fun _ _ => r, fun _ _ => l true, fun _ _ => l false,
    fun a i => u a i none, fun a i b => u a i (some b),
    fun a i => s (some (true, a, i)), fun a i => s (some (false, a, i)), s none⟩
  refine ⟨G, ⟨hr, hdom⟩, fun _ _ => ⟨hr, hdom⟩, ?_, ?_, ?_⟩
  · intro a i
    convert @hl using 1
    funext j
    cases j <;> rfl
  · intro a i
    convert @hu a i using 1
    funext j
    cases j <;> rfl
  · convert @hs using 1
    funext j
    rcases j with _ | ⟨j, a, i⟩
    · rfl
    · cases j <;> rfl

omit [Fintype ι] in
theorem column_mix (x : Node m ι → Space n) (a : Fin m) (i : ι) :
    (∑ j ∈ Finset.univ.erase (some a),
      ((j.elim (G.JtoU a i) (G.BtoU a i) : ℚ) : ℝ) •
        x (j.elim .J (fun b => .B b i))) = side G x a i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fintype.sum_option, side,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), add_sub_assoc]
  rfl

theorem sink_mix (x : Node m ι → Space n) :
    (∑ j : Option (Bool × Fin m × ι),
      ((j.elim G.ZtoSink (fun t =>
        if t.1 then G.DtoSink t.2.1 t.2.2 else G.FtoSink t.2.1 t.2.2) : ℚ) : ℝ) •
        x (j.elim .Z fun t => if t.1 then .D t.2.1 t.2.2 else .F t.2.1 t.2.2)) =
      mix x (sinkGain G) := by
  simp only [mix_sink, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    Option.elim, Bool.false_eq_true, ite_true, ite_false, add_assoc]

omit [Fintype ι] in
theorem pair_mix (x : Node m ι → Space n) (a : Fin m) (i : ι) :
    (∑ j : Bool, ((if j then G.AtoHL a i else G.BtoHL a i : ℚ) : ℝ) •
      x (if j then .A a i else .B a i)) =
      (G.AtoHL a i : ℝ) • x (.A a i) + (G.BtoHL a i : ℝ) • x (.B a i) := by
  simp

end Networks.Parity
