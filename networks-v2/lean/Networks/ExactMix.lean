import Networks.ExactTopology

/-!
# Gain sums in the exact relay channel

These identities evaluate the physical gain rows on arbitrary transmitted
words, including zero words in silent blocks.
-/

noncomputable section
namespace Networks.Exact.Wiring

open Letters.Channel
open scoped BigOperators Classical

variable {m n : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Evaluate one rational gain row on the transmitted words. -/
def netMix (x : Node m ι → Space n) (r : Node m ι → ℚ) : Space n :=
  ∑ u, (r u : ℝ) • x u

private def wire (v : Node m ι) (q : ℚ) (u : Node m ι) : ℚ :=
  if u = v then q else 0

omit [DecidableEq ι] in
private theorem mix_add (x : Node m ι → Space n) (r s : Node m ι → ℚ) :
    netMix x (r + s) = netMix x r + netMix x s := by
  simp [netMix, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem mix_sum {κ : Type} (x : Node m ι → Space n) (S : Finset κ)
    (r : κ → Node m ι → ℚ) :
    netMix x (∑ i ∈ S, r i) = ∑ i ∈ S, netMix x (r i) := by
  simp only [netMix, Finset.sum_apply, Rat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem mix_wire (x : Node m ι → Space n) (v : Node m ι) (q : ℚ) :
    netMix x (wire v q) = (q : ℝ) • x v := by
  unfold netMix wire
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

omit [Fintype ι] in
private theorem sum_wire_at {κ : Type} [DecidableEq κ] (f : κ → Node m ι)
    (hf : Function.Injective f) (S : Finset κ) (q : κ → ℚ) (a : κ) :
    (∑ j ∈ S, wire (f j) (q j)) (f a) = if a ∈ S then q a else 0 := by
  simp only [Finset.sum_apply, wire, hf.eq_iff, Finset.sum_ite_eq]

section Signals

variable (H : ScalarIC ι) (G : Gains m ι) (g : ℚ) (x : Node m ι → Space n)

theorem mix_rootA (t : Fin m) (i : ι) :
    netMix x (gain H G g (.rootA t i)) = 0 := by
  simp [netMix, gain]

theorem mix_rootB (t : Fin m) (i : ι) :
    netMix x (gain H G g (.rootB t i)) = 0 := by
  simp [netMix, gain]

theorem mix_rootW :
    netMix x (gain H G g .rootW) = 0 := by
  simp [netMix, gain]

theorem mix_rootBranch :
    netMix x (gain H G g .rootBranch) = 0 := by
  simp [netMix, gain]

theorem mix_A (t : Fin m) (i : ι) :
    netMix x (gain H G g (.A t i)) =
      (G.e : ℝ) • x (.rootA t i) := by
  rw [show gain H G g (.A t i) = wire (.rootA t i) G.e by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_B (t : Fin m) (i : ι) :
    netMix x (gain H G g (.B t i)) =
      (G.dg : ℝ) • x (.rootB t i) := by
  rw [show gain H G g (.B t i) = wire (.rootB t i) G.dg by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_W :
    netMix x (gain H G g .W) =
      (G.b : ℝ) • x .rootW := by
  rw [show gain H G g .W = wire .rootW G.b by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_E (t : Fin m) (i : ι) :
    netMix x (gain H G g (.E t i)) =
      (G.AtoE t i : ℝ) • x (.A t i) := by
  rw [show gain H G g (.E t i) = wire (.A t i) (G.AtoE t i) by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_H (t : Fin m) (i : ι) :
    netMix x (gain H G g (.H t i)) =
      (G.AtoHL t i : ℝ) • x (.A t i) + (G.BtoHL t i : ℝ) • x (.B t i) := by
  rw [show gain H G g (.H t i) = wire (.A t i) (G.AtoHL t i) + wire (.B t i) (G.BtoHL t i) by
    funext u
    cases u <;> simp [gain, wire]]
  simp only [mix_add, mix_wire]

theorem mix_L (t : Fin m) (i : ι) :
    netMix x (gain H G g (.L t i)) =
      (G.AtoHL t i : ℝ) • x (.A t i) + (G.BtoHL t i : ℝ) • x (.B t i) := by
  rw [show gain H G g (.L t i) = wire (.A t i) (G.AtoHL t i) + wire (.B t i) (G.BtoHL t i) by
    funext u
    cases u <;> simp [gain, wire]]
  simp only [mix_add, mix_wire]

theorem mix_Y :
    netMix x (gain H G g .Y) =
      (G.WtoY : ℝ) • x .W := by
  rw [show gain H G g .Y = wire .W G.WtoY by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_J :
    netMix x (gain H G g .J) =
      (G.l : ℝ) • x .X + (G.WtoJ : ℝ) • x .W := by
  rw [show gain H G g .J = wire .X G.l + wire .W G.WtoJ by
    funext u
    cases u <;> simp [gain, wire]]
  simp only [mix_add, mix_wire]

theorem mix_D (t : Fin m) (i : ι) :
    netMix x (gain H G g (.D t i)) =
      ((G.dg : ℝ) / 2) • (x (.H t i) + x (.U t i)) := by
  rw [show gain H G g (.D t i) = wire (.H t i) (G.dg / 2) + wire (.U t i) (G.dg / 2) by
    funext u
    cases u <;> simp [gain, wire]]
  simp only [mix_add, mix_wire, Rat.cast_div, Rat.cast_ofNat, smul_add]

theorem mix_Lout (t : Fin m) (i : ι) :
    netMix x (gain H G g (.Lout t i)) =
      (G.e : ℝ) • x (.L t i) := by
  rw [show gain H G g (.Lout t i) = wire (.L t i) G.e by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_Z :
    netMix x (gain H G g .Z) =
      (G.l : ℝ) • x .X + (G.mu : ℝ) • x .Y := by
  rw [show gain H G g .Z = wire .X G.l + wire .Y G.mu by
    funext u
    cases u <;> simp [gain, wire]]
  simp only [mix_add, mix_wire]

theorem mix_branch :
    netMix x (gain H G g .branch) =
      (g : ℝ) • x .rootBranch := by
  rw [show gain H G g .branch = wire .rootBranch g by
    funext u
    cases u <;> simp [gain, wire]]
  exact mix_wire _ _ _

theorem mix_X :
    netMix x (gain H G g .X) =
      (G.WtoX : ℝ) • x .W + ∑ t, ∑ i, (G.BtoX t i : ℝ) • x (.B t i) := by
  let f := fun ti : Fin m × ι => Node.B ti.1 ti.2
  have hf : Function.Injective f := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h
    simpa [f] using h
  have hr : gain H G g .X = wire .W G.WtoX +
      (∑ ti : Fin m × ι, wire (f ti) (G.BtoX ti.1 ti.2)) := by
    funext u
    cases u <;> try solve | simp [gain, f, wire, Finset.sum_apply]
    case B t i =>
      have hh := sum_wire_at f hf Finset.univ (fun ti => G.BtoX ti.1 ti.2) (t, i)
      simp only [Pi.add_apply, gain]
      rw [show Node.B t i = f (t, i) from rfl, hh]
      simp [f, wire]
  rw [hr]
  simp only [mix_add, mix_sum, mix_wire, Fintype.sum_prod_type, f]

/-- U hears W and J plus the B transmissions from the other rows in its column. -/
def side (t : Fin m) (i : ι) : Space n :=
  (G.WtoU t i : ℝ) • x .W + ((G.JtoU t i : ℝ) • x .J +
    ∑ s ∈ Finset.univ.erase t, (G.BtoU t i s : ℝ) • x (.B s i))

theorem mix_U (t : Fin m) (i : ι) :
    netMix x (gain H G g (.U t i)) =
      H.signal (fun j => x (.E t j)) i + side G x t i := by
  let row := fun j : ι => Node.E t j
  let col := fun s : Fin m => Node.B s i
  have hrow : Function.Injective row := by
    intro j j' h
    simpa [row] using h
  have hcol : Function.Injective col := by
    intro s s' h
    simpa [col] using h
  have hr : gain H G g (.U t i) =
      (∑ j, wire (row j) (H.gain i j)) + (wire .W (G.WtoU t i) +
        (wire .J (G.JtoU t i) + ∑ s ∈ Finset.univ.erase t, wire (col s) (G.BtoU t i s))) := by
    funext u
    cases u <;> try solve | simp [gain, row, col, wire, Finset.sum_apply]
    case E s j =>
      by_cases hs : s = t
      · subst s
        have hh := sum_wire_at row hrow Finset.univ (H.gain i) j
        simp only [Pi.add_apply, gain]
        rw [show Node.E t j = row j from rfl, hh]
        simp [row, col, wire, Finset.sum_apply]
      · simp [gain, row, col, wire, Finset.sum_apply, hs]
    case B s j =>
      by_cases hj : j = i
      · subst j
        have hh := sum_wire_at col hcol (Finset.univ.erase t) (G.BtoU t i) s
        simp only [Pi.add_apply, gain, and_true]
        rw [show Node.B s i = col s from rfl, hh]
        simp [row, col, wire, Finset.sum_apply]
      · simp [gain, row, col, wire, Finset.sum_apply, hj]
  rw [hr]
  simp only [mix_add, mix_sum, mix_wire, ScalarIC.signal, side, row, col]

theorem mix_sink :
    netMix x (sinkGain G g) = ((if g = 0 then 0 else G.branchToSink : ℚ) : ℝ) • x .branch +
      ((G.ZtoSink : ℝ) • x .Z + ((∑ t, ∑ i, (G.DtoSink t i : ℝ) • x (.D t i)) +
        ∑ t, ∑ i, (G.LoutToSink t i : ℝ) • x (.Lout t i))) := by
  let f := fun ti : Fin m × ι => Node.D ti.1 ti.2
  let e := fun ti : Fin m × ι => Node.Lout ti.1 ti.2
  have hf : Function.Injective f := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h
    simpa [f] using h
  have he : Function.Injective e := by
    rintro ⟨t, i⟩ ⟨s, j⟩ h
    simpa [e] using h
  have hr : sinkGain G g = wire .branch (if g = 0 then 0 else G.branchToSink) +
      (wire .Z G.ZtoSink + ((∑ ti : Fin m × ι, wire (f ti) (G.DtoSink ti.1 ti.2)) +
        ∑ ti : Fin m × ι, wire (e ti) (G.LoutToSink ti.1 ti.2))) := by
    funext u
    cases u <;> try solve | simp [sinkGain, f, e, wire, Finset.sum_apply]
    case D t i =>
      have hh := sum_wire_at f hf Finset.univ (fun ti => G.DtoSink ti.1 ti.2) (t, i)
      simp only [Pi.add_apply, sinkGain]
      rw [show Node.D t i = f (t, i) from rfl, hh]
      simp [f, e, wire, Finset.sum_apply]
    case Lout t i =>
      have hh := sum_wire_at e he Finset.univ (fun ti => G.LoutToSink ti.1 ti.2) (t, i)
      simp only [Pi.add_apply, sinkGain]
      rw [show Node.Lout t i = e (t, i) from rfl, hh]
      simp [f, e, wire, Finset.sum_apply]
  rw [hr]
  simp only [mix_add, mix_sum, mix_wire, Fintype.sum_prod_type, f, e]

end Signals

section Physical

variable (H : ScalarIC ι) (G : Gains m ι) (g : ℚ)
  (c : RelayCode (Node m ι) n) (w : c.Base)

local notation "net" => channel H G g
local notation "tx" => (fun u => RelayChannel.transmit net c u w)

theorem observed_eq (v : Node m ι) :
    (net).observed c v w = (sourceGain G g v : ℝ) • c.send w.1 +
      netMix tx (gain H G g v) + w.2 v := rfl

theorem observed_rootA (t : Fin m) (i : ι) :
    (net).observed c (.rootA t i) w =
      (G.source : ℝ) • c.send w.1 + w.2 (.rootA t i) := by
  simp [observed_eq, sourceGain, mix_rootA]

theorem observed_rootB (t : Fin m) (i : ι) :
    (net).observed c (.rootB t i) w =
      (G.source : ℝ) • c.send w.1 + w.2 (.rootB t i) := by
  simp [observed_eq, sourceGain, mix_rootB]

theorem observed_rootW :
    (net).observed c .rootW w =
      (G.source : ℝ) • c.send w.1 + w.2 .rootW := by
  simp [observed_eq, sourceGain, mix_rootW]

theorem observed_rootBranch :
    (net).observed c .rootBranch w =
      ((if g = 0 then 0 else G.source : ℚ) : ℝ) • c.send w.1 + w.2 .rootBranch := by
  simp [observed_eq, sourceGain, mix_rootBranch]

theorem observed_A (t : Fin m) (i : ι) :
    (net).observed c (.A t i) w =
      (G.e : ℝ) • tx (.rootA t i) + w.2 (.A t i) := by
  simp [observed_eq, sourceGain, mix_A]

theorem observed_B (t : Fin m) (i : ι) :
    (net).observed c (.B t i) w =
      (G.dg : ℝ) • tx (.rootB t i) + w.2 (.B t i) := by
  simp [observed_eq, sourceGain, mix_B]

theorem observed_W :
    (net).observed c .W w =
      (G.b : ℝ) • tx .rootW + w.2 .W := by
  simp [observed_eq, sourceGain, mix_W]

theorem observed_E (t : Fin m) (i : ι) :
    (net).observed c (.E t i) w =
      (G.AtoE t i : ℝ) • tx (.A t i) + w.2 (.E t i) := by
  simp [observed_eq, sourceGain, mix_E]

theorem observed_H (t : Fin m) (i : ι) :
    (net).observed c (.H t i) w =
      (G.AtoHL t i : ℝ) • tx (.A t i) + (G.BtoHL t i : ℝ) • tx (.B t i) + w.2 (.H t i) := by
  simp [observed_eq, sourceGain, mix_H]

theorem observed_L (t : Fin m) (i : ι) :
    (net).observed c (.L t i) w =
      (G.AtoHL t i : ℝ) • tx (.A t i) + (G.BtoHL t i : ℝ) • tx (.B t i) + w.2 (.L t i) := by
  simp [observed_eq, sourceGain, mix_L]

theorem observed_X :
    (net).observed c .X w =
      (G.WtoX : ℝ) • tx .W + (∑ t, ∑ i, (G.BtoX t i : ℝ) • tx (.B t i)) + w.2 .X := by
  simp [observed_eq, sourceGain, mix_X]

theorem observed_Y :
    (net).observed c .Y w =
      (G.WtoY : ℝ) • tx .W + w.2 .Y := by
  simp [observed_eq, sourceGain, mix_Y]

theorem observed_J :
    (net).observed c .J w =
      (G.l : ℝ) • tx .X + (G.WtoJ : ℝ) • tx .W + w.2 .J := by
  simp [observed_eq, sourceGain, mix_J]

theorem observed_U (t : Fin m) (i : ι) :
    (net).observed c (.U t i) w =
      H.signal (fun j => tx (.E t j)) i + side G tx t i + w.2 (.U t i) := by
  simp [observed_eq, sourceGain, mix_U]

theorem observed_D (t : Fin m) (i : ι) :
    (net).observed c (.D t i) w =
      ((G.dg : ℝ) / 2) • (tx (.H t i) + tx (.U t i)) + w.2 (.D t i) := by
  simp [observed_eq, sourceGain, mix_D]

theorem observed_Lout (t : Fin m) (i : ι) :
    (net).observed c (.Lout t i) w =
      (G.e : ℝ) • tx (.L t i) + w.2 (.Lout t i) := by
  simp [observed_eq, sourceGain, mix_Lout]

theorem observed_Z :
    (net).observed c .Z w =
      (G.l : ℝ) • tx .X + (G.mu : ℝ) • tx .Y + w.2 .Z := by
  simp [observed_eq, sourceGain, mix_Z]

theorem observed_branch :
    (net).observed c .branch w =
      (g : ℝ) • tx .rootBranch + w.2 .branch := by
  simp [observed_eq, sourceGain, mix_branch]

theorem subtract_side (t : Fin m) (i : ι) :
    (net).observed c (.U t i) w - side G tx t i =
      H.signal (fun j => tx (.E t j)) i + w.2 (.U t i) := by
  rw [observed_U, add_right_comm, add_sub_cancel_right]

theorem signal_eq :
    (net).signal c w = netMix tx (sinkGain G g) := rfl

theorem received_eq (s : c.Sample) :
    (net).received c s = netMix (fun u => (net).transmit c u s.1) (sinkGain G g) + s.2 := rfl

end Physical

end Networks.Exact.Wiring
