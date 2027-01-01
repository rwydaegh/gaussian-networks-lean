import Networks.ExactTopology
import Networks.RelayBridge

namespace Networks.Exact.Phys

variable {k : ℕ}

def gateUpstream : Set (Node k (Fin k)) := {u | level u = 0}

def gateBoundary : Set (Node k (Fin k)) := {u | level u = 1}

def destBoundary : Set (Node k (Fin k)) := {u | level u = 5 ∨ u = .Z ∨ u = .branch}

def destUpstream : Set (Node k (Fin k)) := destBoundaryᶜ

theorem mem_gateBoundary (u : Node k (Fin k)) : u ∈ gateBoundary ↔
    (∃ t i, u = .A t i) ∨ (∃ t i, u = .B t i) ∨ u = .W ∨ u = .branch := by
  cases u <;> simp [gateBoundary, level]

theorem mem_destBoundary (u : Node k (Fin k)) : u ∈ destBoundary ↔
    (∃ t i, u = .D t i) ∨ (∃ t i, u = .Lout t i) ∨ u = .Z ∨ u = .branch := by
  cases u <;> simp [destBoundary, level]

variable (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)

private theorem source_support (u : Node k (Fin k)) (h : sourceGain G g u ≠ 0) :
    u ∈ gateUpstream := by
  cases u <;> simp [gateUpstream, level, sourceGain] at h ⊢

private theorem sink_support (u : Node k (Fin k)) (h : sinkGain G g u ≠ 0) :
    u ∈ destBoundary := by
  cases u <;> simp [destBoundary, level, sinkGain] at h ⊢

private theorem gate_children (v u : Node k (Fin k)) (hu : u ∈ gateUpstream)
    (he : gain H G g v u ≠ 0) : v ∈ gateBoundary := by
  cases u <;> simp [gateUpstream, level] at hu <;>
    cases v <;> simp [gateBoundary, level, gain] at he ⊢

private theorem dest_parents (v u : Node k (Fin k)) (he : gain H G g v u ≠ 0) :
    u ∈ destUpstream := by
  have hlt := acyclic H G g v u he
  have hl : level v ≤ 5 := by cases v <;> simp [level]
  change ¬ (level u = 5 ∨ u = .Z ∨ u = .branch)
  rintro (hu | rfl | rfl)
  · omega
  · cases v <;> exact he rfl
  · cases v <;> exact he rfl

theorem gateCut : (channel H G g).Cut gateUpstream gateBoundary where
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    intro u (hu : level u = 0) (hv : level u = 1)
    omega
  source := source_support G g
  sink := by
    intro u hu h0
    have hs := sink_support G g u hu
    change level u = 5 ∨ u = .Z ∨ u = .branch at hs
    change level u = 0 at h0
    rcases hs with hs | rfl | rfl
    · omega
    · simp [level] at h0
    · simp [level] at h0
  parents := by
    intro v u hv he
    have hl := acyclic H G g v u he
    change level v = 0 ∨ level v = 1 at hv
    change level u = 0
    omega
  children := fun v u hu he => Or.inr (gate_children H G g v u hu he)

theorem destCut : (channel H G g).Cut destUpstream destBoundary where
  disjoint := Set.disjoint_left.mpr fun _ hn hm => hn hm
  source := by
    intro u hu
    have h0 := source_support G g u hu
    change level u = 0 at h0
    change ¬ (level u = 5 ∨ u = .Z ∨ u = .branch)
    rintro (h5 | rfl | rfl)
    · omega
    · simp [level] at h0
    · simp [level] at h0
  sink := fun u hu hn => hn (sink_support G g u hu)
  parents := fun v u _ he => dest_parents H G g v u he
  children := by
    intro v _ _ _
    exact em (v ∈ destBoundary) |>.elim Or.inr Or.inl

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory

theorem info_le_dest_boundary {n : ℕ} (c : RelayCode (Node k (Fin k)) n) :
    info c.law (fun w => w.1.1) ((channel H G g).received c) ≤
      info c.baseLaw Prod.fst ((channel H G g).boundary c destBoundary) := by
  let N := channel H G g
  have hc : N.Cut destUpstream destBoundary := destCut H G g
  obtain ⟨f, hf, he⟩ := N.signal_factor c hc
  refine (N.info_received_le c).trans ?_
  rw [funext he]
  exact info_noise measurable_fst (N.measurable_boundary c destBoundary)
    ((RelayChannel.measurable_mask _).comp measurable_snd) (N.boundary_indep c hc) hf

end Networks.Exact.Phys
