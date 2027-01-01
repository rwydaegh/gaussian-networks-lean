import Networks.GapAugModel
import Networks.FullRelayModel
import Networks.CutIndex

/-! The shared Gaussian labels and the observations selected at a middle cut. -/

noncomputable section

namespace Networks.GapAugCut

open Gap Matrix Letters.Channel
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p : ℕ}

abbrev Physical (m p : ℕ) (ι : Type) := Option (AugNode m p ι)

/-- The gate network has no direct source-to-sink link. -/
def full (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (m p : ℕ) :
    FullRelayChannel (AugNode m p ι) where
  toRelayChannel := augChannel C h focus m p
  direct := 0

/-- The source has its own symbol. Each pair H,U uses the U symbol. -/
def share : Physical m p ι → Physical m p ι
  | some (.main (.H i)) => some (.main (.U i))
  | a => a

abbrev outputNode {S : Finset (AugNode m p ι)} (r : CutIndex.Output S) : Physical m p ι :=
  r.map Subtype.val

abbrev inputNode {S : Finset (AugNode m p ι)} (b : CutIndex.Input S) : Physical m p ι :=
  b.map Subtype.val

/-- A coordinate remains available when no relay outside the cut sends it. -/
def available (S : Finset (AugNode m p ι)) : Physical m p ι → Prop
  | none => True
  | some (.main (.U i)) => .main (.U i) ∈ S ∧ .main (.H i) ∈ S
  | some (.main (.H _)) => False
  | some a => a ∈ S

instance (S : Finset (AugNode m p ι)) (a : Physical m p ι) : Decidable (available S a) :=
  Classical.propDecidable _

omit [Fintype ι] [DecidableEq ι] in
theorem not_available_right (S : Finset (AugNode m p ι)) (r : AugNode m p ι) (hr : r ∉ S) :
    ¬ available S (share (some r)) := by
  cases r <;> try simpa [share, available]
  case main r =>
    cases r <;> simp [share, available, hr]

omit [Fintype ι] [DecidableEq ι] in
/-- An unavailable label used by a sender can be looked up among the other inputs. -/
theorem known_of_not_available {S : Finset (AugNode m p ι)} {b : Physical m p ι}
    (hb : ¬ available S (share b)) :
    ∃ r : {r // r ∉ S}, share (some r.val) = share b := by
  cases b with
  | none => exact (hb trivial).elim
  | some b =>
    cases b with
    | first i => exact ⟨⟨.first i, hb⟩, rfl⟩
    | last i => exact ⟨⟨.last i, hb⟩, rfl⟩
    | pad i => exact ⟨⟨.pad i, hb⟩, rfl⟩
    | main b =>
      cases b with
      | R i => exact ⟨⟨.main (.R i), hb⟩, rfl⟩
      | P i => exact ⟨⟨.main (.P i), hb⟩, rfl⟩
      | E i => exact ⟨⟨.main (.E i), hb⟩, rfl⟩
      | D i => exact ⟨⟨.main (.D i), hb⟩, rfl⟩
      | H i | U i =>
        by_cases hU : AugNode.main (.U i) ∈ S
        · exact ⟨⟨.main (.H i), fun hi => hb ⟨hU, hi⟩⟩, rfl⟩
        · exact ⟨⟨.main (.U i), hU⟩, rfl⟩

/-- The physical gain from a transmitter to a receiver, including both terminals. -/
def physicalGain (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) :
    Physical m p ι → Physical m p ι → ℝ
  | none, none => 0
  | none, some b => augSink b
  | some a, none => augSource a
  | some a, some b => augGain C h focus m p a b

/-- All transmissions with the same label add before the receiver noise. -/
def labelGain (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (a : Physical m p ι) : Physical m p ι → ℝ
  | some (.main (.H _)) => 0
  | some (.main (.U i)) => physicalGain C h focus a (some (.main (.U i))) +
      physicalGain C h focus a (some (.main (.H i)))
  | b => physicalGain C h focus a b

/-- The coefficient of a still hidden Gaussian input in a right observation. -/
def residual (C : ScalarIC ι) (h : ι → ℚ) (focus : ι)
    (S : Finset (AugNode m p ι)) (b : Physical m p ι) (a : CutIndex.Output S) : ℝ :=
  if available S b then labelGain C h focus (outputNode a) b else 0

/-- A choice of the one observation charged to a user at a middle cut. -/
inductive Pick (m p : ℕ) (ι : Type) where
  | firstGate
  | broadcastE
  | broadcastH
  | padIn (a : Fin p)
  | padOut (a : Fin p)
  | coherent
  | core
  deriving DecidableEq

/-- The chosen input is a label, so the coherent gate uses the U label. -/
def pickSender (i : ι) : Pick m p ι → AugNode m p ι
  | .firstGate => .main (.R i)
  | .broadcastE | .broadcastH | .padIn _ => .main (.P i)
  | .padOut a => .pad a
  | .coherent => .main (.U i)
  | .core => .main (.E i)

def pickReceiver (i : ι) : Pick m p ι → AugNode m p ι
  | .firstGate => .main (.P i)
  | .broadcastE => .main (.E i)
  | .broadcastH | .padOut _ => .main (.H i)
  | .padIn a => .pad a
  | .coherent => .main (.D i)
  | .core => .main (.U i)

/-- Witness conditions that depend on the padded topology. -/
def legalPick (focus i : ι) : Pick m p ι → Prop
  | .broadcastH => p = 0 ∨ i ≠ focus
  | .padIn _ | .padOut _ => i = focus
  | _ => True

omit [Fintype ι] in
/-- Middle cut selection in the order of the four gate cases. -/
theorem exists_pick (focus i : ι) {S : Finset (AugNode m p ι)}
    (hR : AugNode.main (.R i) ∈ S) (hD : AugNode.main (.D i) ∉ S) :
    ∃ q : Pick m p ι, legalPick focus i q ∧
      available S (some (pickSender i q)) ∧ pickReceiver i q ∉ S := by
  by_cases hP : AugNode.main (.P i) ∈ S
  · by_cases hE : AugNode.main (.E i) ∈ S
    · by_cases hH : AugNode.main (.H i) ∈ S
      · by_cases hU : AugNode.main (.U i) ∈ S
        · exact ⟨.coherent, trivial, ⟨hU, hH⟩, hD⟩
        · exact ⟨.core, trivial, hE, hU⟩
      · by_cases hh : p = 0 ∨ i ≠ focus
        · exact ⟨.broadcastH, hh, hP, hH⟩
        · push Not at hh
          by_cases hpad : ∃ a : Fin p, AugNode.pad a ∉ S
          · obtain ⟨a, ha⟩ := hpad
            exact ⟨.padIn a, hh.2, hP, ha⟩
          · let a : Fin p := ⟨0, Nat.pos_of_ne_zero hh.1⟩
            exact ⟨.padOut a, hh.2, Classical.not_not.mp (fun ha => hpad ⟨a, ha⟩), hH⟩
    · exact ⟨.broadcastE, trivial, hP, hE⟩
  · exact ⟨.firstGate, trivial, hR, hP⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sender_injective (focus : ι) (q : ι → Pick m p ι)
    (hq : ∀ i, legalPick focus i (q i)) :
    Function.Injective (fun i => some (pickSender i (q i))) := by
  intro i j he
  have hi := hq i
  have hj := hq j
  cases hqi : q i <;> cases hqj : q j <;>
    simp_all [pickSender, legalPick]

/-- A selected gate row depends only on the chosen label. The other pad
inputs are discarded, so a padded H row sees only the chosen pad input. -/
theorem chosen_gain (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (i j : ι)
    (q : ι → Pick m p ι) (hq : ∀ a, legalPick focus a (q a)) :
    labelGain C h focus (some (pickReceiver i (q i))) (some (pickSender j (q j))) =
      if q i = .core then (if q j = .core then (C.gain i j : ℝ) else 0)
      else if i = j then (h i : ℝ) else 0 := by
  have hi := hq i
  have hj := hq j
  by_cases he : i = j
  · subst j
    cases hqi : q i <;> simp_all [pickReceiver, pickSender, labelGain, physicalGain,
      augGain, gain, legalPick, Rat.cast_div]
    · rcases hi with hi | hi <;> simp [*]
  · cases hqi : q i <;> cases hqj : q j <;>
      simp_all [pickReceiver, pickSender, labelGain, physicalGain,
        augGain, gain, legalPick, eq_comm]

end Networks.GapAugCut
