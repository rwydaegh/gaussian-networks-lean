import Networks.ExactBoundaryGaussian
import Networks.ExactBridgeCuts
import Networks.ExactObs
import Networks.ExactMix

/-! Marginals for the entrance and destination labels, including the branch. -/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
  RelayChannel Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

private def CutRate (S : Set (Node k (Fin k))) (Y : c.Base → Label n) (q : ℝ) : Prop :=
  let I := info c.baseLaw (upstream c S) Y
  I ≠ ∞ ∧ I.toReal / n = q

private theorem paddedRate {S B : Set (Node k (Fin k))} (cut : (N).Cut S B)
    {v : Node k (Fin k)} (hv : v ∈ B) {X : c.Base → Space n}
    (hobs : ∀ w, (N).observed c v w = X w + w.2 v)
    (hX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    CutRate c S (fun w => ((N).observed c v w, 0, 0)) (output c.baseLaw X) := by
  unfold CutRate
  rw [noiseCut_info_const (N) c ((0, 0) : Space n × Space n)]
  have h := noiseCut_info_at (N) c cut hv hobs hX
  exact ⟨h.1, by rw [h.2, output]⟩

private theorem rate_A (hp : (N).average c) (t i : Fin k) :
    CutRate c gateUpstream (fun w => gateObs H G g c w (.a t i))
      (marginal H G g c (.a t i)) := by
  have hv : Node.A t i ∈ gateBoundary := rfl
  have hd : Disjoint (gateUpstream ∪ {Node.A t i}) {Node.E t i} := by
    refine Set.disjoint_left.mpr ?_
    intro u hu he
    obtain rfl : u = .E t i := he
    simp [gateUpstream, level] at hu
  have he : info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w (.a t i)) =
      info c.baseLaw (upstream c gateUpstream) ((N).observed c (.A t i)) := by
    simpa [gateObs, gateTruncate, observations, labels, mask] using
      noiseCut_info_pad (N) c (gateCut H G g) hv hd
        ((measurable_pi_apply (Node.E t i)).prodMk (measurable_const (a := (0 : Space n))))
  have h := noiseCut_info_at (N) c (gateCut H G g) hv
    (X := scale (G.e : ℝ) (tx (.rootA t i)))
    (fun w => Wiring.observed_A H G g c w t i)
    (scale_energy _ (hp.2 (.rootA t i)).1)
  unfold CutRate
  rw [he]
  exact ⟨h.1, by rw [h.2]; rfl⟩

private theorem rate_B (hp : (N).average c) (t i : Fin k) :
    CutRate c gateUpstream (fun w => gateObs H G g c w (.b t i))
      (marginal H G g c (.b t i)) := by
  have hv : Node.B t i ∈ gateBoundary := rfl
  let T : Set (Node k (Fin k)) := {Node.H t i, Node.L t i}
  have hd : Disjoint (gateUpstream ∪ {Node.B t i}) T := by
    refine Set.disjoint_left.mpr ?_
    intro u hu hT
    rcases (show u = .H t i ∨ u = .L t i by simpa [T] using hT) with rfl | rfl <;>
      simp [gateUpstream, level] at hu
  have he : info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w (.b t i)) =
      info c.baseLaw (upstream c gateUpstream) ((N).observed c (.B t i)) := by
    simpa [gateObs, gateTruncate, observations, T, mask] using
      noiseCut_info_pad (N) c (gateCut H G g) hv hd
        ((measurable_pi_apply (Node.H t i)).prodMk (measurable_pi_apply (Node.L t i)))
  have h := noiseCut_info_at (N) c (gateCut H G g) hv
    (X := scale (G.dg : ℝ) (tx (.rootB t i)))
    (fun w => Wiring.observed_B H G g c w t i)
    (scale_energy _ (hp.2 (.rootB t i)).1)
  unfold CutRate
  rw [he]
  exact ⟨h.1, by rw [h.2]; rfl⟩

private theorem rate_W (hp : (N).average c) :
    CutRate c gateUpstream (fun w => gateObs H G g c w .j)
      (output c.baseLaw (scale (G.b : ℝ) (tx .rootW))) := by
  have hv : Node.W ∈ gateBoundary (k := k) := rfl
  have hd : Disjoint (gateUpstream (k := k) ∪ {Node.W}) {Node.Y} := by
    refine Set.disjoint_left.mpr ?_
    intro u hu hy
    obtain rfl : u = .Y := hy
    simp [gateUpstream, level] at hu
  have he : info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w .j) =
      info c.baseLaw (upstream c gateUpstream) ((N).observed c .W) := by
    simpa [gateObs, gateTruncate, observations, mask] using
      noiseCut_info_pad (N) c (gateCut H G g) hv hd
        ((measurable_pi_apply Node.Y).prodMk (measurable_const (a := (0 : Space n))))
  have h := noiseCut_info_at (N) c (gateCut H G g) hv
    (X := scale (G.b : ℝ) (tx .rootW))
    (Wiring.observed_W H G g c)
    (scale_energy _ (hp.2 .rootW).1)
  unfold CutRate
  rw [he]
  exact ⟨h.1, by rw [h.2, output]⟩

private theorem rate_D (hp : (N).average c) (t i : Fin k) :
    CutRate c destUpstream (fun w => observations H G g c w (.d t i))
      (marginal H G g c (.d t i)) := by
  have hm (v : Node k (Fin k)) :
      Measurable (scale (G.dg : ℝ) (tx v)) :=
    ((N).measurable_transmit c v).const_smul (G.dg : ℝ)
  refine paddedRate H G g c (destCut H G g) (v := .D t i)
    (by simp [destBoundary, level]) ?_ ?_
  · intro w
    simpa [coherentSignal, scale, smul_add, smul_smul, div_eq_mul_inv, mul_comm] using
      Wiring.observed_D H G g c w t i
  · exact coherentSignal_energy (hm _) (hm _) (scale_energy _ (hp.2 (.H t i)).1)
      (scale_energy _ (hp.2 (.U t i)).1)

private theorem rate_L (hp : (N).average c) (t i : Fin k) :
    CutRate c destUpstream (fun w => observations H G g c w (.l t i))
      (marginal H G g c (.l t i)) :=
  paddedRate H G g c (destCut H G g) (v := .Lout t i)
    (by simp [destBoundary, level]) (Wiring.observed_Lout H G g c · t i)
    (scale_energy _ (hp.2 (.L t i)).1)

private theorem rate_Z (hp : (N).average c) :
    CutRate c destUpstream (fun w => observations H G g c w .z)
      (marginal H G g c .z) :=
  paddedRate H G g c (destCut H G g) (v := .Z)
    (by simp [destBoundary]) (Wiring.observed_Z H G g c)
    (mix_energy _ _ ((N).measurable_transmit c .X) ((N).measurable_transmit c .Y)
      (hp.2 .X).1 (hp.2 .Y).1)

def gateMarginal (o : Obs k k) :=
  match o with
  | .j => output c.baseLaw (scale (G.b : ℝ) (tx .rootW))
  | _ => marginal H G g c o

theorem gate_marginal (hp : (N).average c) (i : Obs k k) (hi : i ∈ gates) :
    let I := info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w i)
    I ≠ ∞ ∧ I.toReal / n = gateMarginal H G g c i := by
  cases i with
  | a t i => exact rate_A H G g c hp t i
  | b t i => exact rate_B H G g c hp t i
  | j => exact rate_W H G g c hp
  | _ => simp [gates, Accounting.side, Accounting.row, col, A, B, J] at hi

theorem dest_marginal (hp : (N).average c) (i : Obs k k) (hi : i ∈ dest ∪ Z) :
    let I := info c.baseLaw (upstream c destUpstream) (fun w => observations H G g c w i)
    I ≠ ∞ ∧ I.toReal / n = marginal H G g c i := by
  cases i with
  | d t i => exact rate_D H G g c hp t i
  | l t i => exact rate_L H G g c hp t i
  | z => exact rate_Z H G g c hp
  | _ => simp [dest, Accounting.D, L, Z] at hi

theorem branch_marginal (hp : (N).average c) {S B : Set (Node k (Fin k))}
    (cut : (N).Cut S B) (hv : Node.branch ∈ B) :
    let I := info c.baseLaw (upstream c S)
      (fun w => (((N).observed c .branch w, 0, 0) : Label n))
    I ≠ ∞ ∧ I.toReal / n = output c.baseLaw (scale (g : ℝ) (tx .rootBranch)) :=
  paddedRate H G g c cut hv (Wiring.observed_branch H G g c)
    (scale_energy _ (hp.2 .rootBranch).1)

end Networks.Exact.Phys
