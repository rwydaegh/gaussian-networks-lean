import Networks.HeatExperiment

/-! The interference depends only on the other words in the receiver's neighborhood. -/

noncomputable section

open Letters.Channel Networks.CoreScore Networks.Lupin
open scoped BigOperators Classical

namespace Networks.Heat.Experiment

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {link : Links}
variable (X : Experiment V n Δ ε link T)

abbrev Rest (i : V) := ∀ j : (senders X.E i).erase (i,false), Networks.LupinDiscrete.Alphabet X.S j

def rest (i : V) : X.Atom → X.Rest i :=
  HeatPosterior.proj id ((senders X.E i).erase (i,false))

private theorem rest_B_mem (i : V) : (i,true) ∈ (senders X.E i).erase (i,false) := by
  simp [senders, neighborhood]

private theorem rest_A_mem (i j : V) (hj : j ∈ incoming X.E i) :
    (j,false) ∈ (senders X.E i).erase (i,false) := by
  have hne : j ≠ i := fun h => X.hE.loopless i (mem_incoming.mp (h ▸ hj))
  simp [hne, senders, neighborhood, hj]

def restInterference (i : V) (u : X.Rest i) : Space n :=
  X.emit (i,true) (u ⟨(i,true), X.rest_B_mem i⟩) +
    ∑ j ∈ (incoming X.E i).attach,
      Real.sqrt (physicalXi link) • X.emit (j.1,false) (u ⟨(j.1,false), X.rest_A_mem i j.1 j.2⟩)

theorem L_eq_restInterference (i : V) : X.L i = X.restInterference i ∘ X.rest i := by
  funext ω
  change X.L i ω = X.B i ω +
    ∑ j ∈ (incoming X.E i).attach, Real.sqrt (physicalXi link) • X.A j ω
  exact (congrArg (X.B i ω + ·) (Finset.sum_attach (incoming X.E i)
    (fun j => Real.sqrt (physicalXi link) • X.A j ω))).symm

end Networks.Heat.Experiment
