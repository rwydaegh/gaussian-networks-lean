import Networks.GapModel
import Networks.ExactBase

/-!
# Terminal banks and padding paths

The bank size selects the terminal links. Zero uses the direct links.
A positive size inserts two banks of unit-gain links. Each padding
relay gives another two-hop path from the focused P to the focused H.
-/

namespace Networks.Gap

open Letters.Channel

inductive AugNode (m p : ℕ) (ι : Type) where
  | first (a : Fin m)
  | main (v : Node ι)
  | last (a : Fin m)
  | pad (a : Fin p)
  deriving Fintype, DecidableEq

variable {ι : Type} {m p : ℕ}

private def augNodeEquiv : AugNode m p ι ≃ Fin m ⊕ Node ι ⊕ Fin m ⊕ Fin p where
  toFun
    | .first a => .inl a
    | .main v => .inr (.inl v)
    | .last a => .inr (.inr (.inl a))
    | .pad a => .inr (.inr (.inr a))
  invFun
    | .inl a => .first a
    | .inr (.inl v) => .main v
    | .inr (.inr (.inl a)) => .last a
    | .inr (.inr (.inr a)) => .pad a
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with a | v | a | a <;> rfl

theorem card_augNode [Fintype ι] :
    Fintype.card (AugNode m p ι) = 2 * m + 6 * Fintype.card ι + p := by
  rw [Fintype.card_congr augNodeEquiv]
  simp only [Fintype.card_sum, Fintype.card_fin, card_node]
  omega

/-- The vertex count includes the separate source and sink. -/
def augNodeCount (ι : Type) [Fintype ι] (m p : ℕ) : ℕ :=
  Fintype.card (AugNode m p ι) + 2

theorem augNodeCount_eq [Fintype ι] :
    augNodeCount ι m p = 2 * m + 6 * Fintype.card ι + p + 2 := by
  rw [augNodeCount, card_augNode]

/-- At most seven relay levels are used, so each terminal-to-terminal
path has at most eight edges. -/
def augLevel : AugNode m p ι → ℕ
  | .first _ => 0
  | .main (.H _) => 4
  | .main v => level v + 1
  | .last _ => 6
  | .pad _ => 3

def augSource [Fintype ι] : AugNode m p ι → ℚ
  | .first _ => 1
  | .main (.R _) => if m = 0 then endpointGain (Fintype.card ι) else 0
  | _ => 0

def augSink [Fintype ι] : AugNode m p ι → ℚ
  | .last _ => 1
  | .main (.D _) => if m = 0 then endpointGain (Fintype.card ι) else 0
  | _ => 0

variable [DecidableEq ι] (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)

/-- The row index is the receiver and the column index is the transmitter. -/
def augGain (m p : ℕ) : AugNode m p ι → AugNode m p ι → ℚ
  | .main (.R _), .first _ => 1
  | .last _, .main (.D _) => 1
  | .pad _, .main (.P j) => if j = focus then h focus else 0
  | .main (.H i), .pad _ => if i = focus then h i else 0
  | .main (.H i), .main (.P j) =>
    if p ≠ 0 ∧ i = focus then 0 else gain C h (.H i) (.P j)
  | .main v, .main u => gain C h v u
  | _, _ => 0

private theorem aug_acyclic (v u : AugNode m p ι) (he : augGain C h focus m p v u ≠ 0) :
    augLevel u < augLevel v := by
  cases v <;> cases u <;> try exact (he rfl).elim
  case main.first v a =>
    cases v <;> first | exact (he rfl).elim | norm_num [augLevel, level]
  case main.main v u =>
    cases v <;> cases u <;> first | exact (he rfl).elim | norm_num [augLevel, level]
  case main.last v a => cases v <;> exact (he rfl).elim
  case main.pad v a =>
    cases v <;> first | exact (he rfl).elim | norm_num [augLevel, level]
  case last.main a u =>
    cases u <;> first | exact (he rfl).elim | norm_num [augLevel, level]
  case pad.main a u =>
    cases u <;> first | exact (he rfl).elim | norm_num [augLevel, level]

variable [Fintype ι]

/-- The rational graph data can be evaluated on any finite user type. -/
def augChannel (m p : ℕ) : RelayChannel (AugNode m p ι) where
  source := augSource
  gain := augGain C h focus m p
  sink := augSink
  level := augLevel
  acyclic := aug_acyclic C h focus

omit [DecidableEq ι] [Fintype ι] in
theorem augLevel_le (v : AugNode m p ι) : augLevel v ≤ 6 := by
  cases v
  case main v => cases v <;> norm_num [augLevel, level]
  all_goals norm_num [augLevel]

theorem aug_level_le (v : AugNode m p ι) : (augChannel C h focus m p).level v ≤ 6 :=
  augLevel_le v

omit [Fintype ι] in
private theorem aug_internal_property (Q : ℚ → Prop) (h0 : Q 0) (h1 : Q 1)
    (hh : ∀ i, Q (h i)) (hmain : ∀ v u, Q (gain C h v u)) (v u : AugNode m p ι) :
    Q (augGain C h focus m p v u) := by
  cases v <;> cases u <;> try exact h0
  case main.first v a => cases v <;> first | exact h1 | exact h0
  case main.main v u =>
    cases v <;> cases u <;> simp only [augGain] <;> try exact hmain _ _
    case H.P i j =>
      split
      · exact h0
      · exact hmain (.H i) (.P j)
  case main.last v a => cases v <;> exact h0
  case main.pad v a =>
    cases v <;> try exact h0
    case H i =>
      simp only [augGain]
      split
      · exact hh i
      · exact h0
  case last.main a u => cases u <;> first | exact h1 | exact h0
  case pad.main a u =>
    cases u <;> try exact h0
    case P j =>
      simp only [augGain]
      split
      · exact hh focus
      · exact h0

private theorem aug_internal_abs_le_one (hh : ∀ i, |h i| ≤ 1)
    (hC : ∀ i j, |C.gain i j| ≤ 1) (v u : AugNode m p ι) :
    |augGain C h focus m p v u| ≤ 1 :=
  aug_internal_property C h focus (fun q => |q| ≤ 1) (by norm_num) (by norm_num) hh
    (gain_abs_le_one C h hh hC) v u

/-- A direct endpoint needs the endpoint gain. The banked topology has
unit endpoint gains and needs only the assumption that the bound is at least one. -/
theorem aug_gain_abs_le (m p : ℕ) (hh : ∀ i, |h i| ≤ 1)
    (hC : ∀ i j, |C.gain i j| ≤ 1) {B : ℚ} (hB : 1 ≤ B)
    (hEnd : m = 0 → endpointGain (Fintype.card ι) ≤ B) :
    (∀ v, |(augChannel C h focus m p).source v| ≤ B) ∧
    (∀ v u, |(augChannel C h focus m p).gain v u| ≤ B) ∧
    (∀ u, |(augChannel C h focus m p).sink u| ≤ B) := by
  have h0 := zero_le_one.trans hB
  have hg := zero_le_one.trans (endpointGain_one_le (Fintype.card ι))
  have edge : |(if m = 0 then endpointGain (Fintype.card ι) else (0 : ℚ))| ≤ B := by
    split
    · simpa only [abs_of_nonneg hg] using hEnd ‹m = 0›
    · simpa only [abs_zero] using h0
  refine ⟨?_, fun v u => (aug_internal_abs_le_one C h focus hh hC v u).trans hB, ?_⟩
  · intro v
    change |augSource v| ≤ B
    cases v
    case main v => cases v <;> first | exact edge | simpa [augSource] using h0
    all_goals first | simpa [augSource] using hB | simpa [augSource] using h0
  · intro v
    change |augSink v| ≤ B
    cases v
    case main v => cases v <;> first | exact edge | simpa [augSink] using h0
    all_goals first | simpa [augSink] using hB | simpa [augSink] using h0

theorem aug_gain_abs_le_endpoint (m p : ℕ) (hh : ∀ i, |h i| ≤ 1)
    (hC : ∀ i j, |C.gain i j| ≤ 1) :
    (∀ v, |(augChannel C h focus m p).source v| ≤ endpointGain (Fintype.card ι)) ∧
    (∀ v u, |(augChannel C h focus m p).gain v u| ≤ endpointGain (Fintype.card ι)) ∧
    (∀ u, |(augChannel C h focus m p).sink u| ≤ endpointGain (Fintype.card ι)) :=
  aug_gain_abs_le C h focus m p hh hC (endpointGain_one_le _) (fun _ => le_rfl)

theorem aug_gain_abs_le_one (m p : ℕ) (hm : m ≠ 0) (hh : ∀ i, |h i| ≤ 1)
    (hC : ∀ i j, |C.gain i j| ≤ 1) :
    (∀ v, |(augChannel C h focus m p).source v| ≤ 1) ∧
    (∀ v u, |(augChannel C h focus m p).gain v u| ≤ 1) ∧
    (∀ u, |(augChannel C h focus m p).sink u| ≤ 1) :=
  aug_gain_abs_le C h focus m p hh hC le_rfl (fun hz => (hm hz).elim)

private abbrev AugDyadic (q : ℚ) : Prop := q = 0 ∨ Exact.PosDyadic q

private theorem aug_dyadic_ite (b : Prop) [Decidable b] {a d : ℚ}
    (ha : AugDyadic a) (hd : AugDyadic d) : AugDyadic (if b then a else d) := by
  split <;> assumption

private theorem aug_dyadic_half {q : ℚ} (hq : Exact.PosDyadic q) : AugDyadic (q / 2) := by
  obtain ⟨hq0, a, b, hab⟩ := hq
  refine Or.inr ⟨by positivity, a, b + 1, ?_⟩
  rw [hab, pow_succ, div_div]

theorem aug_dyadic (m p : ℕ) (hh : ∀ i, Exact.PosDyadic (h i))
    (hC : ∀ i j, C.gain i j = 0 ∨ Exact.PosDyadic (C.gain i j)) :
    (∀ v, (augChannel C h focus m p).source v = 0 ∨
      Exact.PosDyadic ((augChannel C h focus m p).source v)) ∧
    (∀ v, (augChannel C h focus m p).sink v = 0 ∨
      Exact.PosDyadic ((augChannel C h focus m p).sink v)) ∧
    (∀ v u, (augChannel C h focus m p).gain v u = 0 ∨
      Exact.PosDyadic ((augChannel C h focus m p).gain v u)) := by
  have zero : AugDyadic 0 := Or.inl rfl
  have one : AugDyadic 1 := Or.inr ⟨by norm_num, 1, 0, by norm_num⟩
  have endGain : AugDyadic (endpointGain (Fintype.card ι)) := by
    refine Or.inr ⟨by unfold endpointGain; positivity, 2 ^ ((Fintype.card ι + 1) / 2), 0, ?_⟩
    simp [endpointGain]
  have edge := aug_dyadic_ite (m = 0) endGain zero
  have main (v u : Node ι) : AugDyadic (gain C h v u) := by
    cases v <;> cases u
    case P.R i j => exact aug_dyadic_ite (j = i) (Or.inr (hh i)) zero
    case E.P i j => exact aug_dyadic_ite (j = i) (Or.inr (hh i)) zero
    case H.P i j => exact aug_dyadic_ite (j = i) (Or.inr (hh i)) zero
    case U.E i j => exact hC i j
    case D.H i j => exact aug_dyadic_ite (j = i) (aug_dyadic_half (hh i)) zero
    case D.U i j => exact aug_dyadic_ite (j = i) (aug_dyadic_half (hh i)) zero
    all_goals exact zero
  refine ⟨?_, ?_, ?_⟩
  · intro v
    change AugDyadic (augSource v)
    cases v
    case main v => cases v <;> first | exact edge | exact zero
    all_goals first | exact one | exact zero
  · intro v
    change AugDyadic (augSink v)
    cases v
    case main v => cases v <;> first | exact edge | exact zero
    all_goals first | exact one | exact zero
  · exact aug_internal_property C h focus AugDyadic zero one (fun i => Or.inr (hh i)) main

noncomputable section

variable {n : ℕ}

private def augWire (v : AugNode m p ι) (q : ℚ) (u : AugNode m p ι) : ℚ :=
  if u = v then q else 0

private def augMix (x : AugNode m p ι → Space n) (r : AugNode m p ι → ℚ) : Space n :=
  ∑ u, (r u : ℝ) • x u

omit [DecidableEq ι] in
private theorem augMix_zero (x : AugNode m p ι → Space n) :
    augMix x 0 = 0 := by
  simp [augMix]

omit [DecidableEq ι] in
private theorem augMix_add (x : AugNode m p ι → Space n) (r s : AugNode m p ι → ℚ) :
    augMix x (r + s) = augMix x r + augMix x s := by
  simp [augMix, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem augMix_sum (x : AugNode m p ι → Space n) {κ : Type}
    (S : Finset κ) (r : κ → AugNode m p ι → ℚ) :
    augMix x (∑ i ∈ S, r i) = ∑ i ∈ S, augMix x (r i) := by
  simp only [augMix, Finset.sum_apply, Rat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem augMix_wire (x : AugNode m p ι → Space n) (v : AugNode m p ι) (q : ℚ) :
    augMix x (augWire v q) = (q : ℝ) • x v := by
  unfold augMix augWire
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

variable (c : RelayCode (AugNode m p ι) n) (w : c.Base)
local notation "net" => augChannel C h focus m p
local notation "tx" => (fun u => RelayChannel.transmit (augChannel C h focus m p) c u w)

private theorem aug_observed_eq (v : AugNode m p ι) :
    (net).observed c v w = (augSource v : ℝ) • c.send w.1 +
      augMix tx (augGain C h focus m p v) + w.2 v := rfl

theorem aug_observed_first (a : Fin m) :
    (net).observed c (.first a) w = c.send w.1 + w.2 (.first a) := by
  have hrow : augGain C h focus m p (.first a) = 0 := by
    funext u
    cases u <;> rfl
  rw [aug_observed_eq, hrow, augMix_zero]
  simp [augSource]

theorem aug_observed_last (a : Fin m) :
    (net).observed c (.last a) w = (∑ i, (tx) (.main (.D i))) + w.2 (.last a) := by
  have hrow : augGain C h focus m p (.last a) =
      ∑ i, augWire (.main (.D i)) 1 := by
    funext u
    cases u
    case main u =>
      cases u
      case D i =>
        simp only [augWire, augGain, Finset.sum_apply, AugNode.main.injEq, Node.D.injEq,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      all_goals simp [augWire, augGain, Finset.sum_apply]
    all_goals simp [augWire, augGain, Finset.sum_apply]
  rw [aug_observed_eq, hrow, augMix_sum]
  simp [augMix_wire, augSource]

theorem aug_observed_pad (a : Fin p) :
    (net).observed c (.pad a) w = (h focus : ℝ) • (tx) (.main (.P focus)) + w.2 (.pad a) := by
  have hrow : augGain C h focus m p (.pad a) = augWire (.main (.P focus)) (h focus) := by
    funext u
    cases u <;> try simp [augWire, augGain]
    case main u => cases u <;> simp [augWire, augGain]
  rw [aug_observed_eq, hrow, augMix_wire]
  simp [augSource]

theorem aug_observed_R (i : ι) :
    (net).observed c (.main (.R i)) w =
      (if m = 0 then (endpointGain (Fintype.card ι) : ℝ) • c.send w.1
       else ∑ a, (tx) (.first a)) + w.2 (.main (.R i)) := by
  have hrow : augGain C h focus m p (.main (.R i)) =
      ∑ a, augWire (.first a) 1 := by
    funext u
    cases u <;> simp [augWire, augGain, Finset.sum_apply, gain]
  rw [aug_observed_eq, hrow, augMix_sum]
  by_cases hm : m = 0
  · subst m
    simp [augMix_wire, augSource]
  · simp [augMix_wire, augSource, hm]

theorem aug_observed_P (i : ι) :
    (net).observed c (.main (.P i)) w =
      (h i : ℝ) • (tx) (.main (.R i)) + w.2 (.main (.P i)) := by
  have hrow : augGain C h focus m p (.main (.P i)) = augWire (.main (.R i)) (h i) := by
    funext u
    cases u <;> try simp [augWire, augGain]
    case main u => cases u <;> simp [augWire, augGain, gain]
  rw [aug_observed_eq, hrow, augMix_wire]
  simp [augSource]

theorem aug_observed_E (i : ι) :
    (net).observed c (.main (.E i)) w =
      (h i : ℝ) • (tx) (.main (.P i)) + w.2 (.main (.E i)) := by
  have hrow : augGain C h focus m p (.main (.E i)) = augWire (.main (.P i)) (h i) := by
    funext u
    cases u <;> try simp [augWire, augGain]
    case main u => cases u <;> simp [augWire, augGain, gain]
  rw [aug_observed_eq, hrow, augMix_wire]
  simp [augSource]

theorem aug_observed_H (i : ι) :
    (net).observed c (.main (.H i)) w =
      (if p ≠ 0 ∧ i = focus then ∑ a, (h i : ℝ) • (tx) (.pad a)
       else (h i : ℝ) • (tx) (.main (.P i))) + w.2 (.main (.H i)) := by
  by_cases hi : p ≠ 0 ∧ i = focus
  · have hrow : augGain C h focus m p (.main (.H i)) =
        ∑ a, augWire (.pad a) (h i) := by
      funext u
      cases u <;> try simp [augWire, augGain, Finset.sum_apply, hi, hi.2]
      case main u => cases u <;> simp [augWire, augGain, Finset.sum_apply, gain, hi, hi.2]
    rw [aug_observed_eq, hrow, augMix_sum]
    simp [augMix_wire, augSource, hi]
  · have hrow : augGain C h focus m p (.main (.H i)) = augWire (.main (.P i)) (h i) := by
      funext u
      cases u <;> try simp [augWire, augGain]
      case main u => cases u <;> simp [augWire, augGain, gain, hi]
      case pad a =>
        have hp : p ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)
        have hne : i ≠ focus := fun he => hi ⟨hp, he⟩
        simp [augWire, augGain, hne]
    rw [aug_observed_eq, hrow, augMix_wire]
    simp [augSource, hi]

theorem aug_observed_U (i : ι) :
    (net).observed c (.main (.U i)) w =
      C.signal (fun j => (tx) (.main (.E j))) i + w.2 (.main (.U i)) := by
  have hrow : augGain C h focus m p (.main (.U i)) =
      ∑ j, augWire (.main (.E j)) (C.gain i j) := by
    funext u
    cases u <;> try simp [augWire, augGain, Finset.sum_apply]
    case main u => cases u <;> simp [augWire, augGain, Finset.sum_apply, gain]
  rw [aug_observed_eq, hrow, augMix_sum]
  simp [augMix_wire, augSource, ScalarIC.signal]

theorem aug_observed_D (i : ι) :
    (net).observed c (.main (.D i)) w =
      (↑(h i / 2) : ℝ) • ((tx) (.main (.H i)) + (tx) (.main (.U i))) + w.2 (.main (.D i)) := by
  have hrow : augGain C h focus m p (.main (.D i)) =
      augWire (.main (.H i)) (h i / 2) + augWire (.main (.U i)) (h i / 2) := by
    funext u
    cases u <;> try simp [augWire, augGain]
    case main u => cases u <;> simp [augWire, augGain, gain]
  rw [aug_observed_eq, hrow, augMix_add, augMix_wire, augMix_wire, smul_add]
  simp [augSource]

theorem aug_signal_eq :
    (net).signal c w =
      if m = 0 then ∑ i, (endpointGain (Fintype.card ι) : ℝ) • (tx) (.main (.D i))
      else ∑ a, (tx) (.last a) := by
  change augMix tx augSink = _
  by_cases hm : m = 0
  · have hrow : (augSink : AugNode m p ι → ℚ) =
        ∑ i, augWire (.main (.D i)) (endpointGain (Fintype.card ι)) := by
      funext u
      cases u <;> try simp [augWire, augSink, Finset.sum_apply, hm]
      case main u => cases u <;> simp [augWire, augSink, Finset.sum_apply, hm]
      case last a => exact ((Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)) hm).elim
    rw [hrow, augMix_sum]
    simp [augMix_wire, hm]
  · have hrow : (augSink : AugNode m p ι → ℚ) = ∑ a, augWire (.last a) 1 := by
      funext u
      cases u <;> try simp [augWire, augSink, Finset.sum_apply, hm]
      case main u => cases u <;> simp [augWire, augSink, Finset.sum_apply, hm]
    rw [hrow, augMix_sum]
    simp [augMix_wire, hm]

theorem aug_received_eq (s : c.Sample) :
    (net).received c s =
      (if m = 0 then
        ∑ i, (endpointGain (Fintype.card ι) : ℝ) • (net).transmit c (.main (.D i)) s.1
       else ∑ a, (net).transmit c (.last a) s.1) + s.2 := by
  rw [RelayChannel.received, aug_signal_eq]

end
end Networks.Gap
