import Networks.FullRelayModel

/-!
Finite certificates for successful decoding. The channel gains and every
interval endpoint are rational. Each row specifies one possible message,
a box of noises and the transmitted words on that box. The index none
refers to the source for transmission and the sink for reception.
-/
noncomputable section
namespace Networks.Enum

open Letters.Channel MeasureTheory ProbabilityTheory

structure Path (ι : Type) (n : ℕ) where
  msg : ℕ
  sent : Option ι → Fin n → ℚ
  lo : Option ι → Fin n → ℚ
  hi : Option ι → Fin n → ℚ

variable {ι M : Type} {n N : ℕ}

def noise (w : (M × (ι → Space n)) × Space n) (i : Option ι) (t : Fin n) : ℝ :=
  match i with
  | none => w.2 t
  | some j => w.1.2 j t

def Inside (p : Path ι n) (w : (M × (ι → Space n)) × Space n) : Prop :=
  ∀ i t, noise w i t ∈ Set.Ico (p.lo i t : ℝ) (p.hi i t : ℝ)

def Covered (p : Fin N → Path ι n) (e : M → ℕ)
    (w : (M × (ι → Space n)) × Space n) : Prop :=
  ∃ a, e w.1.1 = (p a).msg ∧ Inside (p a) w

variable [Fintype ι]

def mean (H : FullRelayChannel ι) (p : Path ι n) (i : Option ι) (t : Fin n) : ℚ :=
  match i with
  | none => H.direct * p.sent none t + ∑ j, H.sink j * p.sent (some j) t
  | some k => H.source k * p.sent none t + ∑ j, H.gain k j * p.sent (some j) t

def Sep (H : FullRelayChannel ι) (p q : Path ι n) (i : Option ι) (t : Fin n) : Prop :=
  mean H p i t + p.hi i t ≤ mean H q i t + q.lo i t ∨
    mean H q i t + q.hi i t ≤ mean H p i t + p.lo i t

structure Valid (H : FullRelayChannel ι) (m : ℕ) (p : Fin N → Path ι n) : Prop where
  pos : 0 < m
  msg : ∀ a, (p a).msg < m
  energy : ∀ a i, ∑ t, (p a).sent i t ^ 2 ≤ (n : ℚ)
  source : ∀ a b, (p a).msg = (p b).msg → ∀ t, (p a).sent none t = (p b).sent none t
  disjoint : ∀ a b, a ≠ b → (p a).msg = (p b).msg →
    ∃ i t, (p a).hi i t ≤ (p b).lo i t ∨ (p b).hi i t ≤ (p a).lo i t
  relay : ∀ a b i t, (p a).sent (some i) t ≠ (p b).sent (some i) t →
    ∃ s < t, Sep H (p a) (p b) (some i) s
  sink : ∀ a b, (p a).msg ≠ (p b).msg → ∃ t, Sep H (p a) (p b) none t

def mass (m : ℕ) (p : Fin N → Path ι n) : ℝ :=
  (∑ a, ∏ i : Option ι, ∏ t : Fin n, (gaussianReal 0 1).real
    (Set.Ico ((p a).lo i t : ℝ) ((p a).hi i t : ℝ))) / (m : ℝ)

end Networks.Enum
