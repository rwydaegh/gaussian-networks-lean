import Networks.RelayModel
import Networks.CoreModel
import Mathlib.Tactic.DeriveFintype

/-!
# One-copy scalar relay network

The source and sink are separate terminals of `RelayChannel`. Each of the
six relays per core user adds one independent noise word in the relay model.
The P transmitter has one word, shared by its two outgoing links. Each D
observes the sum of its two incoming signals with one noise word.
-/

namespace Networks.Gap

open Letters.Channel

inductive Node (ι : Type) where
  | R (i : ι)
  | P (i : ι)
  | E (i : ι)
  | H (i : ι)
  | U (i : ι)
  | D (i : ι)
  deriving Fintype, DecidableEq

variable {ι : Type}

def nodeEquiv : Node ι ≃ Fin 6 × ι where
  toFun
    | .R i => (0, i)
    | .P i => (1, i)
    | .E i => (2, i)
    | .H i => (3, i)
    | .U i => (4, i)
    | .D i => (5, i)
  invFun x := ![Node.R, Node.P, Node.E, Node.H, Node.U, Node.D] x.1 x.2
  left_inv v := by cases v <;> rfl
  right_inv := by
    rintro ⟨j, i⟩
    fin_cases j <;> rfl

theorem card_node [Fintype ι] : Fintype.card (Node ι) = 6 * Fintype.card ι := by
  rw [Fintype.card_congr (nodeEquiv (ι := ι)), Fintype.card_prod, Fintype.card_fin]

/-- Physical vertex count, including the source and sink. -/
def nodeCount (ι : Type) [Fintype ι] : ℕ := Fintype.card (Node ι) + 2

theorem nodeCount_eq [Fintype ι] : nodeCount ι = 6 * Fintype.card ι + 2 := by
  rw [nodeCount, card_node]

/-- The two end links use the same gain. -/
def endpointGain (k : ℕ) : ℚ := 2 ^ ((k + 1) / 2)

theorem endpointGain_one_le (k : ℕ) : 1 ≤ endpointGain k := by
  exact one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)

theorem endpoint_rate_margin (k : ℕ) :
    (k : ℝ) * (Real.log 2 / 2) < Real.log (1 + (endpointGain k : ℝ) ^ 2) / 2 := by
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (((k + 1) / 2) * 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlog : Real.log ((2 : ℝ) ^ k) < Real.log (1 + (endpointGain k : ℝ) ^ 2) := by
    apply Real.log_lt_log (by positivity)
    rw [endpointGain, Rat.cast_pow, Rat.cast_ofNat, ← pow_mul]
    linarith
  rw [Real.log_pow] at hlog
  linarith

def level : Node ι → ℕ
  | .R _ => 0
  | .P _ => 1
  | .E _ | .H _ => 2
  | .U _ => 3
  | .D _ => 4

def sourceGain (g : ℚ) : Node ι → ℚ
  | .R _ => g
  | _ => 0

def sinkGain (g : ℚ) : Node ι → ℚ
  | .D _ => g
  | _ => 0

variable [DecidableEq ι] (C : ScalarIC ι) (h : ι → ℚ)

/-- A gain row is indexed by the receiving relay, then by the transmitting
relay. The final case lists every absent link. -/
def gain : Node ι → Node ι → ℚ
  | .P i, .R j => if j = i then h i else 0
  | .E i, .P j | .H i, .P j => if j = i then h i else 0
  | .U i, .E j => C.gain i j
  | .D i, .H j | .D i, .U j => if j = i then h i / 2 else 0
  | _, _ => 0

theorem acyclic (v u : Node ι) (he : gain C h v u ≠ 0) : level u < level v := by
  cases v <;> cases u <;> first | exact (he rfl).elim | norm_num [level]

variable [Fintype ι]

/-- The graph and rational gains are executable on finite user indices. -/
def channel : RelayChannel (Node ι) where
  source := sourceGain (endpointGain (Fintype.card ι))
  gain := gain C h
  sink := sinkGain (endpointGain (Fintype.card ι))
  level := level
  acyclic := acyclic C h

theorem gain_abs_le_one (hh : ∀ i, |h i| ≤ 1) (hcore : ∀ i j, |C.gain i j| ≤ 1)
    (v u : Node ι) : |(channel C h).gain v u| ≤ 1 := by
  have hh₂ (i : ι) : |h i / 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    linarith [hh i]
  have hzero : |(0 : ℚ)| ≤ 1 := by norm_num
  have bounded (p : Prop) [Decidable p] {q : ℚ} (hq : |q| ≤ 1) :
      |(if p then q else 0)| ≤ 1 := by
    split <;> assumption
  cases v <;> cases u
  case P.R i j => exact bounded (j = i) (hh i)
  case E.P i j => exact bounded (j = i) (hh i)
  case H.P i j => exact bounded (j = i) (hh i)
  case U.E i j => exact hcore i j
  case D.H i j => exact bounded (j = i) (hh₂ i)
  case D.U i j => exact bounded (j = i) (hh₂ i)
  all_goals exact hzero

/-- All relay-to-relay links are bounded by one. The end links have the
stated common upper bound, including when there are no users. -/
theorem gain_abs_le_endpoint (hh : ∀ i, |h i| ≤ 1) (hcore : ∀ i j, |C.gain i j| ≤ 1) :
    (∀ v, |(channel C h).source v| ≤ endpointGain (Fintype.card ι)) ∧
    (∀ v u, |(channel C h).gain v u| ≤ endpointGain (Fintype.card ι)) ∧
    (∀ u, |(channel C h).sink u| ≤ endpointGain (Fintype.card ι)) := by
  have hg := endpointGain_one_le (Fintype.card ι)
  have hg₀ := zero_le_one.trans hg
  refine ⟨?_, fun v u => (gain_abs_le_one C h hh hcore v u).trans hg, ?_⟩
  · intro v
    cases v <;> simp [channel, sourceGain, abs_of_nonneg hg₀, hg₀]
  · intro u
    cases u <;> simp [channel, sinkGain, abs_of_nonneg hg₀, hg₀]

section Banks

/-- Two banks of m relays can replace the large gains at the terminals. -/
inductive BankNode (m : ℕ) (ι : Type) where
  | first (a : Fin m)
  | main (v : Node ι)
  | last (a : Fin m)
  deriving Fintype, DecidableEq

variable {m : ℕ}

private def bankNodeEquiv : BankNode m ι ≃ Fin m ⊕ Node ι ⊕ Fin m where
  toFun
    | .first a => .inl a
    | .main v => .inr (.inl v)
    | .last a => .inr (.inr a)
  invFun
    | .inl a => .first a
    | .inr (.inl v) => .main v
    | .inr (.inr a) => .last a
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with a | v | a <;> rfl

omit [DecidableEq ι] in
theorem bankNodeCount :
    Fintype.card (BankNode m ι) + 2 = 2 * m + 6 * Fintype.card ι + 2 := by
  rw [Fintype.card_congr bankNodeEquiv]
  simp only [Fintype.card_sum, Fintype.card_fin, card_node]
  omega

def bankLevel : BankNode m ι → ℕ
  | .first _ => 0
  | .main v => level v + 1
  | .last _ => 6

def bankGain : BankNode m ι → BankNode m ι → ℚ
  | .main v, .main u => gain C h v u
  | .main v, .first _ => match v with
    | .R _ => 1
    | _ => 0
  | .last _, .main u => match u with
    | .D _ => 1
    | _ => 0
  | _, _ => 0

omit [Fintype ι] in
private theorem bank_acyclic (v u : BankNode m ι) (he : bankGain C h v u ≠ 0) :
    bankLevel u < bankLevel v := by
  cases v <;> cases u
  case main.first v a =>
    cases v <;> first | exact (he rfl).elim | norm_num [bankLevel, level]
  case main.main v u => exact Nat.succ_lt_succ (acyclic C h v u he)
  case last.main a u =>
    cases u <;> first | exact (he rfl).elim | norm_num [bankLevel, level]
  all_goals exact (he rfl).elim

/-- The bank links are complete between the adjacent groups at each end.
All the relay-to-relay links of the one-copy network remain in the main group. -/
def bankChannel (m : ℕ) : RelayChannel (BankNode m ι) where
  source
    | .first _ => 1
    | _ => 0
  gain := bankGain C h
  sink
    | .last _ => 1
    | _ => 0
  level := bankLevel
  acyclic := bank_acyclic C h

theorem bank_gain_abs_le_one (hh : ∀ i, |h i| ≤ 1) (hcore : ∀ i j, |C.gain i j| ≤ 1) :
    (∀ v, |(bankChannel C h m).source v| ≤ 1) ∧
    (∀ v u, |(bankChannel C h m).gain v u| ≤ 1) ∧
    (∀ u, |(bankChannel C h m).sink u| ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    cases v <;> norm_num [bankChannel]
  · intro v u
    cases v <;> cases u
    case main.first v a => cases v <;> norm_num [bankChannel, bankGain]
    case main.main v u => exact gain_abs_le_one C h hh hcore v u
    case last.main a u => cases u <;> norm_num [bankChannel, bankGain]
    all_goals norm_num [bankChannel, bankGain]
  · intro u
    cases u <;> norm_num [bankChannel]

end Banks

noncomputable section

variable {n : ℕ}

private def wire (v : Node ι) (a : ℚ) (u : Node ι) : ℚ := if u = v then a else 0

/-- Evaluate a rational gain row on the words transmitted by the relays. -/
def mix (x : Node ι → Space n) (r : Node ι → ℚ) : Space n :=
  ∑ u, (r u : ℝ) • x u

variable (x : Node ι → Space n)

omit [DecidableEq ι] in
private theorem mix_add (r s : Node ι → ℚ) : mix x (r + s) = mix x r + mix x s := by
  simp [mix, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem mix_sum {κ : Type} (S : Finset κ) (r : κ → Node ι → ℚ) :
    mix x (∑ i ∈ S, r i) = ∑ i ∈ S, mix x (r i) := by
  simp only [mix, Finset.sum_apply, Rat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem mix_wire (v : Node ι) (q : ℚ) : mix x (wire v q) = (q : ℝ) • x v := by
  unfold mix wire
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem mix_R (i : ι) : mix x ((channel C h).gain (.R i)) = 0 := by
  simp [mix, channel, gain]

theorem mix_P (i : ι) : mix x ((channel C h).gain (.P i)) = (h i : ℝ) • x (.R i) := by
  have hg : (channel C h).gain (.P i) = wire (.R i) (h i) := by
    funext u
    cases u <;> simp [channel, gain, wire]
  rw [hg, mix_wire]

theorem mix_E (i : ι) : mix x ((channel C h).gain (.E i)) = (h i : ℝ) • x (.P i) := by
  have hg : (channel C h).gain (.E i) = wire (.P i) (h i) := by
    funext u
    cases u <;> simp [channel, gain, wire]
  rw [hg, mix_wire]

theorem mix_H (i : ι) : mix x ((channel C h).gain (.H i)) = (h i : ℝ) • x (.P i) := by
  have hg : (channel C h).gain (.H i) = wire (.P i) (h i) := by
    funext u
    cases u <;> simp [channel, gain, wire]
  rw [hg, mix_wire]

theorem mix_U (i : ι) : mix x ((channel C h).gain (.U i)) = C.signal (fun j => x (.E j)) i := by
  have hg : (channel C h).gain (.U i) = ∑ j, wire (.E j) (C.gain i j) := by
    funext u
    cases u <;> simp [channel, gain, Finset.sum_apply, wire]
  rw [hg, mix_sum]
  simp [mix_wire, ScalarIC.signal]

theorem mix_D (i : ι) :
    mix x ((channel C h).gain (.D i)) = (↑(h i / 2) : ℝ) • (x (.H i) + x (.U i)) := by
  have hg : (channel C h).gain (.D i) = wire (.H i) (h i / 2) + wire (.U i) (h i / 2) := by
    funext u
    cases u <;> simp [channel, gain, wire]
  rw [hg, mix_add, mix_wire, mix_wire, smul_add]

theorem mix_sink :
    mix x (channel C h).sink = ∑ i, (endpointGain (Fintype.card ι) : ℝ) • x (.D i) := by
  have hg : (channel C h).sink = ∑ i, wire (.D i) (endpointGain (Fintype.card ι)) := by
    funext u
    cases u <;> simp [channel, sinkGain, Finset.sum_apply, wire]
  rw [hg, mix_sum]
  simp [mix_wire]

variable (c : RelayCode (Node ι) n) (w : c.Base)
local notation "net" => channel C h
local notation "tx" => (fun u => RelayChannel.transmit net c u w)

theorem observed_eq (v : Node ι) :
    (net).observed c v w = ((net).source v : ℝ) • c.send w.1 +
      mix (tx) ((net).gain v) + w.2 v := rfl

theorem observed_R (i : ι) :
    (net).observed c (.R i) w =
      (endpointGain (Fintype.card ι) : ℝ) • c.send w.1 + w.2 (.R i) := by
  rw [observed_eq, mix_R]
  simp [channel, sourceGain]

theorem observed_P (i : ι) :
    (net).observed c (.P i) w = (h i : ℝ) • (tx) (.R i) + w.2 (.P i) := by
  rw [observed_eq, mix_P]
  simp [channel, sourceGain]

theorem observed_E (i : ι) :
    (net).observed c (.E i) w = (h i : ℝ) • (tx) (.P i) + w.2 (.E i) := by
  rw [observed_eq, mix_E]
  simp [channel, sourceGain]

theorem observed_H (i : ι) :
    (net).observed c (.H i) w = (h i : ℝ) • (tx) (.P i) + w.2 (.H i) := by
  rw [observed_eq, mix_H]
  simp [channel, sourceGain]

theorem observed_U (i : ι) :
    (net).observed c (.U i) w = C.signal (fun j => (tx) (.E j)) i + w.2 (.U i) := by
  rw [observed_eq, mix_U]
  simp [channel, sourceGain]

theorem observed_D (i : ι) :
    (net).observed c (.D i) w =
      (↑(h i / 2) : ℝ) • ((tx) (.H i) + (tx) (.U i)) + w.2 (.D i) := by
  rw [observed_eq, mix_D]
  simp [channel, sourceGain]

theorem signal_eq :
    (net).signal c w = ∑ i, (endpointGain (Fintype.card ι) : ℝ) • (tx) (.D i) :=
  mix_sink C h (tx)

theorem received_eq (s : c.Sample) :
    (net).received c s =
      (∑ i, (endpointGain (Fintype.card ι) : ℝ) • (net).transmit c (.D i) s.1) + s.2 := by
  rw [RelayChannel.received, signal_eq]

end
end Networks.Gap
