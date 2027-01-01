import Networks.Topology
import Networks.RelayBridge

/-!
# Two cuts of the scalar parity network

The gate cut keeps exactly one noisy observation for each A and B relay
and one each for J and Z. The destination cut has one D and F observation
per cell, plus the same Z as the first cut.
-/

noncomputable section

namespace Networks.Parity

variable {m : ℕ} {ι : Type}

def gateUpstream : Set (Node m ι) := {u | level u = 0}

def gateBoundary : Set (Node m ι) := {u | level u = 1}

def destBoundary : Set (Node m ι) := {u | level u = 4 ∨ u = .Z}

def destUpstream : Set (Node m ι) := destBoundaryᶜ

theorem mem_gateBoundary (u : Node m ι) : u ∈ gateBoundary ↔
    (∃ a i, u = .A a i) ∨ (∃ a i, u = .B a i) ∨ u = .J ∨ u = .Z := by
  cases u <;> simp [gateBoundary, level]

theorem mem_destBoundary (u : Node m ι) : u ∈ destBoundary ↔
    (∃ a i, u = .D a i) ∨ (∃ a i, u = .F a i) ∨ u = .Z := by
  cases u <;> simp [destBoundary, level]

variable [Fintype ι] (H : ScalarIC ι) (G : Gains m ι) (g h : ℚ)

omit [Fintype ι] in
theorem source_support (u : Node m ι) (hu : sourceGain G u ≠ 0) : u ∈ gateUpstream := by
  cases u <;> simp [gateUpstream, level, sourceGain] at hu ⊢

theorem sink_support (u : Node m ι) (hu : sinkGain G u ≠ 0) : u ∈ destBoundary := by
  cases u <;> simp [destBoundary, level, sinkGain, Finset.sum_apply, wire] at hu ⊢

theorem gate_children (v u : Node m ι) (hu : u ∈ gateUpstream)
    (he : gain H G g h v u ≠ 0) : v ∈ gateBoundary := by
  cases u <;> simp [gateUpstream, level] at hu <;>
    cases v <;> simp [gateBoundary, level, gain, Finset.sum_apply, wire] at he ⊢

theorem dest_parents (v u : Node m ι) (he : gain H G g h v u ≠ 0) : u ∈ destUpstream := by
  have hlt := acyclic H G g h v u he
  have hl : level v ≤ 4 := by cases v <;> simp [level]
  change ¬ (level u = 4 ∨ u = .Z)
  rintro (hu | rfl)
  · omega
  · apply he
    cases v <;> simp [gain, Finset.sum_apply, wire]

theorem gateCut : (channel H G g h).Cut gateUpstream gateBoundary where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro u (hu : level u = 0) (hv : level u = 1)
    omega
  source := source_support G
  sink := by
    intro u hu h0
    have hs := sink_support G u hu
    change level u = 4 ∨ u = .Z at hs
    change level u = 0 at h0
    rcases hs with hs | rfl
    · omega
    · simp [level] at h0
  parents := by
    intro v u hv he
    have hl := acyclic H G g h v u he
    change level v = 0 ∨ level v = 1 at hv
    change level u = 0
    omega
  children := fun v u hu he => Or.inr (gate_children H G g h v u hu he)

theorem destCut : (channel H G g h).Cut destUpstream destBoundary where
  disjoint := Set.disjoint_left.mpr fun _ hn hm => hn hm
  source := by
    intro u hu
    have h0 := source_support G u hu
    change level u = 0 at h0
    change ¬ (level u = 4 ∨ u = .Z)
    rintro (h4 | rfl)
    · omega
    · simp [level] at h0
  sink := fun u hu hn => hn (sink_support G u hu)
  parents := fun v u _ he => dest_parents H G g h v u he
  children := by
    intro v u _ _
    exact or_iff_not_imp_left.mpr (fun hn => of_not_not hn)

end Networks.Parity
