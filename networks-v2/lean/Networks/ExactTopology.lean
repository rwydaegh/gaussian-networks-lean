import Networks.ExactBase
import Networks.CoreModel
import Networks.RelayModel
import Mathlib.Tactic.DeriveFintype

/-!
# Wiring of the exact one-message relay network

A row is one copy of the interference channel. The paper takes the number of
rows equal to the number of users. There is one noisy scalar observation per
relay and one transmitted word shared by all its outgoing links.
-/

namespace Networks.Exact

/-- The source and destination are separate from these relay terminals. -/
inductive Node (m : ℕ) (ι : Type) where
  | rootA (t : Fin m) (i : ι)
  | rootB (t : Fin m) (i : ι)
  | rootW
  | A (t : Fin m) (i : ι)
  | B (t : Fin m) (i : ι)
  | W
  | E (t : Fin m) (i : ι)
  | H (t : Fin m) (i : ι)
  | L (t : Fin m) (i : ι)
  | X
  | Y
  | J
  | U (t : Fin m) (i : ι)
  | D (t : Fin m) (i : ι)
  | Lout (t : Fin m) (i : ι)
  | Z
  | rootBranch
  | branch
  deriving Fintype, DecidableEq

/-- The five small gains are shared as in the paper. Each large gain can
be chosen before the block length. `BtoU t i s` is received in row `t`
from row `s` in column `i`. -/
structure Gains (m : ℕ) (ι : Type) where
  e : ℚ
  dg : ℚ
  b : ℚ
  l : ℚ
  mu : ℚ
  source : ℚ
  AtoE : Fin m → ι → ℚ
  AtoHL : Fin m → ι → ℚ
  BtoHL : Fin m → ι → ℚ
  BtoX : Fin m → ι → ℚ
  WtoX : ℚ
  WtoY : ℚ
  WtoJ : ℚ
  WtoU : Fin m → ι → ℚ
  JtoU : Fin m → ι → ℚ
  BtoU : Fin m → ι → Fin m → ℚ
  DtoSink : Fin m → ι → ℚ
  LoutToSink : Fin m → ι → ℚ
  ZtoSink : ℚ
  branchToSink : ℚ

variable {m : ℕ} {ι : Type}

structure Gains.PositiveDyadic (G : Gains m ι) : Prop where
  e : PosDyadic G.e
  dg : PosDyadic G.dg
  b : PosDyadic G.b
  l : PosDyadic G.l
  mu : PosDyadic G.mu
  source : PosDyadic G.source
  AtoE : ∀ t i, PosDyadic (G.AtoE t i)
  AtoHL : ∀ t i, PosDyadic (G.AtoHL t i)
  BtoHL : ∀ t i, PosDyadic (G.BtoHL t i)
  BtoX : ∀ t i, PosDyadic (G.BtoX t i)
  WtoX : PosDyadic G.WtoX
  WtoY : PosDyadic G.WtoY
  WtoJ : PosDyadic G.WtoJ
  WtoU : ∀ t i, PosDyadic (G.WtoU t i)
  JtoU : ∀ t i, PosDyadic (G.JtoU t i)
  BtoU : ∀ t i s, s ≠ t → PosDyadic (G.BtoU t i s)
  DtoSink : ∀ t i, PosDyadic (G.DtoSink t i)
  LoutToSink : ∀ t i, PosDyadic (G.LoutToSink t i)
  ZtoSink : PosDyadic G.ZtoSink
  branchToSink : PosDyadic G.branchToSink

/-- The levels certify an acyclic ordering of the scalar receivers. -/
def level : Node m ι → ℕ
  | .rootA .. | .rootB .. | .rootW | .rootBranch => 0
  | .A .. | .B .. | .W | .branch => 1
  | .E .. | .X | .Y | .H .. | .L .. => 2
  | .J | .Z => 3
  | .U .. => 4
  | .D .. | .Lout .. => 5

def sourceGain (G : Gains m ι) (g : ℚ) : Node m ι → ℚ
  | .rootA .. | .rootB .. | .rootW => G.source
  | .rootBranch => if g = 0 then 0 else G.source
  | _ => 0

def sinkGain (G : Gains m ι) (g : ℚ) : Node m ι → ℚ
  | .D t i => G.DtoSink t i
  | .Lout t i => G.LoutToSink t i
  | .Z => G.ZtoSink
  | .branch => if g = 0 then 0 else G.branchToSink
  | _ => 0

variable [DecidableEq ι]

/-- The first index is the receiver. At U both the copy of the core and its
side broadcasts contribute to the same scalar observation. -/
def gain (H : ScalarIC ι) (G : Gains m ι) (g : ℚ) : Node m ι → Node m ι → ℚ
  | .A t i, .rootA s j => if s = t ∧ j = i then G.e else 0
  | .B t i, .rootB s j => if s = t ∧ j = i then G.dg else 0
  | .W, .rootW => G.b
  | .E t i, .A s j => if s = t ∧ j = i then G.AtoE t i else 0
  | .H t i, .A s j | .L t i, .A s j => if s = t ∧ j = i then G.AtoHL t i else 0
  | .H t i, .B s j | .L t i, .B s j => if s = t ∧ j = i then G.BtoHL t i else 0
  | .X, .B t i => G.BtoX t i
  | .X, .W => G.WtoX
  | .Y, .W => G.WtoY
  | .J, .X | .Z, .X => G.l
  | .J, .W => G.WtoJ
  | .Z, .Y => G.mu
  | .U t i, .E s j => if s = t then H.gain i j else 0
  | .U t i, .B s j => if s ≠ t ∧ j = i then G.BtoU t i s else 0
  | .U t i, .W => G.WtoU t i
  | .U t i, .J => G.JtoU t i
  | .D t i, .H s j | .D t i, .U s j => if s = t ∧ j = i then G.dg / 2 else 0
  | .Lout t i, .L s j => if s = t ∧ j = i then G.e else 0
  | .branch, .rootBranch => g
  | _, _ => 0

theorem acyclic (H : ScalarIC ι) (G : Gains m ι) (g : ℚ) (v u : Node m ι)
    (he : gain H G g v u ≠ 0) : level u < level v := by
  cases v <;> cases u <;> first | exact (he rfl).elim | norm_num [level]

/-- A zero branch gain leaves both branch relays isolated. -/
def channel [Fintype ι] (H : ScalarIC ι) (G : Gains m ι) (g : ℚ) : RelayChannel (Node m ι) where
  source := sourceGain G g
  gain := gain H G g
  sink := sinkGain G g
  level := level
  acyclic := acyclic H G g

/-- Both vertices of the optional branch have no incident edges at gain zero. -/
theorem branch_isolated [Fintype ι] (H : ScalarIC ι) (G : Gains m ι) :
    ∀ v, (channel H G 0).source .rootBranch = 0 ∧ (channel H G 0).source .branch = 0 ∧
      (channel H G 0).sink .rootBranch = 0 ∧ (channel H G 0).sink .branch = 0 ∧
      (channel H G 0).gain .rootBranch v = 0 ∧ (channel H G 0).gain .branch v = 0 ∧
      (channel H G 0).gain v .rootBranch = 0 ∧ (channel H G 0).gain v .branch = 0 := by
  intro v
  cases v <;> simp [channel, sourceGain, sinkGain, gain]

private theorem half_posDyadic {q : ℚ} (hq : PosDyadic q) : PosDyadic (q / 2) := by
  obtain ⟨hq, a, b, rfl⟩ := hq
  refine ⟨by positivity, a, b + 1, ?_⟩
  rw [pow_succ, div_div]

/-- Potential core links are the encoder-to-U links within a single copy. -/
def coreEdge : Node m ι → Node m ι → Prop
  | .U t _, .E s _ => s = t
  | _, _ => False

def branchEdge : Node m ι → Node m ι → Prop
  | .branch, .rootBranch => True
  | _, _ => False

omit [DecidableEq ι] in
theorem source_posDyadic (G : Gains m ι) (hG : G.PositiveDyadic) (g : ℚ)
    (v : Node m ι) (hv : sourceGain G g v ≠ 0) : PosDyadic (sourceGain G g v) := by
  cases v <;> try exact (hv rfl).elim
  all_goals simp only [sourceGain] at hv ⊢
  all_goals
    first
      | exact hG.source
      | split
        · rename_i hz
          exact (hv (ite_eq_left hz)).elim
        · exact hG.source

omit [DecidableEq ι] in
theorem sink_posDyadic (G : Gains m ι) (hG : G.PositiveDyadic) (g : ℚ)
    (v : Node m ι) (hv : sinkGain G g v ≠ 0) : PosDyadic (sinkGain G g v) := by
  cases v <;> try exact (hv rfl).elim
  all_goals simp only [sinkGain] at hv ⊢
  all_goals
    first
      | apply hG.DtoSink
      | apply hG.LoutToSink
      | exact hG.ZtoSink
      | split
        · rename_i hz
          exact (hv (ite_eq_left hz)).elim
        · exact hG.branchToSink

/-- Every added relay-to-relay gain, apart from the free branch gain, is
positive dyadic whenever it is nonzero. -/
theorem gain_posDyadic (H : ScalarIC ι) (G : Gains m ι) (hG : G.PositiveDyadic) (g : ℚ)
    (v u : Node m ι) (hc : ¬ coreEdge v u) (hb : ¬ branchEdge v u)
    (h : gain H G g v u ≠ 0) : PosDyadic (gain H G g v u) := by
  cases v <;> cases u <;> try exact (h rfl).elim
  all_goals
    simp only [gain] at h ⊢
    try (split <;> rename_i hh <;> try exact (h (ite_eq_right hh)).elim)
    first
      | exact (hb trivial).elim
      | exact (hc (by assumption)).elim
      | exact hG.e
      | exact hG.dg
      | exact hG.b
      | exact hG.l
      | exact hG.mu
      | apply hG.AtoE
      | apply hG.AtoHL
      | apply hG.BtoHL
      | apply hG.BtoX
      | exact hG.WtoX
      | exact hG.WtoY
      | exact hG.WtoJ
      | apply hG.WtoU
      | apply hG.JtoU
      | exact hG.BtoU _ _ _ (by rename_i hh; exact hh.1)
      | exact half_posDyadic hG.dg

private theorem nonzero_iff_of_posDyadic {x y : ℚ} (hx : PosDyadic x) (hy : PosDyadic y) :
    x ≠ 0 ↔ y ≠ 0 :=
  iff_of_true (ne_of_gt hx.1) (ne_of_gt hy.1)

omit [DecidableEq ι] in
/-- The source and sink support depend only on whether the branch is present. -/
theorem boundary_support (G G' : Gains m ι) (hG : G.PositiveDyadic) (hG' : G'.PositiveDyadic)
    {g g' : ℚ} (hg : g = 0 ↔ g' = 0) :
    (∀ v, sourceGain G g v ≠ 0 ↔ sourceGain G' g' v ≠ 0) ∧
    (∀ v, sinkGain G g v ≠ 0 ↔ sinkGain G' g' v ≠ 0) := by
  constructor
  · intro v
    cases v <;> simp only [sourceGain]
    all_goals try exact nonzero_iff_of_posDyadic hG.source hG'.source
    by_cases hz : g = 0
    · rw [ite_eq_left hz, ite_eq_left (hg.mp hz)]
    · simpa only [ite_eq_right hz, ite_eq_right (mt hg.mpr hz)] using
        nonzero_iff_of_posDyadic hG.source hG'.source
  · intro v
    cases v <;> simp only [sinkGain]
    all_goals
      first
      | exact nonzero_iff_of_posDyadic (hG.DtoSink _ _) (hG'.DtoSink _ _)
      | exact nonzero_iff_of_posDyadic (hG.LoutToSink _ _) (hG'.LoutToSink _ _)
      | exact nonzero_iff_of_posDyadic hG.ZtoSink hG'.ZtoSink
      | by_cases hz : g = 0
        · rw [ite_eq_left hz, ite_eq_left (hg.mp hz)]
        · simpa only [ite_eq_right hz, ite_eq_right (mt hg.mpr hz)] using
            nonzero_iff_of_posDyadic hG.branchToSink hG'.branchToSink

set_option maxHeartbeats 600000 in
/-- Changing the gains preserves the relay edge set when the core has the
same nonzero positions and the branch has the same presence. -/
theorem gain_support (H H' : ScalarIC ι) (G G' : Gains m ι)
    (hG : G.PositiveDyadic) (hG' : G'.PositiveDyadic)
    {g g' : ℚ} (hg : g = 0 ↔ g' = 0)
    (hH : ∀ i j, H.gain i j = 0 ↔ H'.gain i j = 0) (v u : Node m ι) :
    gain H G g v u ≠ 0 ↔ gain H' G' g' v u ≠ 0 := by
  cases v <;> cases u <;> try rfl
  all_goals
    simp only [gain]
    try (split <;> try rfl)
  all_goals
    first
      | exact not_congr hg
      | exact not_congr (hH _ _)
      | exact nonzero_iff_of_posDyadic hG.e hG'.e
      | exact nonzero_iff_of_posDyadic hG.dg hG'.dg
      | exact nonzero_iff_of_posDyadic hG.b hG'.b
      | exact nonzero_iff_of_posDyadic hG.l hG'.l
      | exact nonzero_iff_of_posDyadic hG.mu hG'.mu
      | exact nonzero_iff_of_posDyadic (hG.AtoE _ _) (hG'.AtoE _ _)
      | exact nonzero_iff_of_posDyadic (hG.AtoHL _ _) (hG'.AtoHL _ _)
      | exact nonzero_iff_of_posDyadic (hG.BtoHL _ _) (hG'.BtoHL _ _)
      | exact nonzero_iff_of_posDyadic (hG.BtoX _ _) (hG'.BtoX _ _)
      | exact nonzero_iff_of_posDyadic hG.WtoX hG'.WtoX
      | exact nonzero_iff_of_posDyadic hG.WtoY hG'.WtoY
      | exact nonzero_iff_of_posDyadic hG.WtoJ hG'.WtoJ
      | exact nonzero_iff_of_posDyadic (hG.WtoU _ _) (hG'.WtoU _ _)
      | exact nonzero_iff_of_posDyadic (hG.JtoU _ _) (hG'.JtoU _ _)
      | exact nonzero_iff_of_posDyadic (hG.BtoU _ _ _ (by rename_i hh; exact hh.1))
          (hG'.BtoU _ _ _ (by rename_i hh; exact hh.1))
      | exact nonzero_iff_of_posDyadic (half_posDyadic hG.dg) (half_posDyadic hG'.dg)

/-- On the physical channel the full edge set is fixed by the core support
and presence of the optional branch. -/
theorem channel_support [Fintype ι] (H H' : ScalarIC ι) (G G' : Gains m ι)
    (hG : G.PositiveDyadic) (hG' : G'.PositiveDyadic)
    {g g' : ℚ} (hg : g = 0 ↔ g' = 0)
    (hH : ∀ i j, H.gain i j = 0 ↔ H'.gain i j = 0) :
    (∀ v, (channel H G g).source v ≠ 0 ↔ (channel H' G' g').source v ≠ 0) ∧
    (∀ v u, (channel H G g).gain v u ≠ 0 ↔ (channel H' G' g').gain v u ≠ 0) ∧
    (∀ v, (channel H G g).sink v ≠ 0 ↔ (channel H' G' g').sink v ≠ 0) := by
  obtain ⟨hs, hd⟩ := boundary_support G G' hG hG' hg
  exact ⟨hs, gain_support H H' G G' hG hG' hg hH, hd⟩

end Networks.Exact
