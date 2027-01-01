import Networks.ExactTopology
import Networks.ExactPower
import Networks.AccountingKL

/-!
Observation laws for the exact relay network. A and B carry the private
receiver noises needed by the local encoders. The common vertex carries W,
the noise used to form Y, and the residual observation at J.
-/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open Accounting
open scoped ENNReal

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

abbrev Label (n : ℕ) := Space n × Space n × Space n

def labels (t : Fin k) (w : c.Base) (i : Fin k) : Label n :=
  ((N).observed c (.A t i) w, w.2 (.E t i), 0)

def encoder (t i : Fin k) (l : Label n) : Space n :=
  c.relay (.E t i) ((G.AtoE t i : ℝ) • c.relay (.A t i) l.1 + l.2.1)

def labelLaw (t : Fin k) := c.baseLaw.map (labels H G g c t)

theorem measurable_labels (t : Fin k) : Measurable (labels H G g c t) :=
  Measurable.of_eval fun i => ((N).measurable_observed c (.A t i)).prodMk
    (((measurable_pi_apply (Node.E t i)).comp measurable_snd).prodMk measurable_const)

theorem measurable_encoder (t i : Fin k) : Measurable (encoder G c t i) :=
  (c.measurable_relay (.E t i)).comp
    ((((c.measurable_relay (.A t i)).comp measurable_fst).const_smul (G.AtoE t i : ℝ)).add
      measurable_snd.fst)

instance labelLaw_probability (t : Fin k) : IsProbabilityMeasure (labelLaw H G g c t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_labels H G g c t).aemeasurable).mpr
    inferInstance

/-- The signal from the core and the receiver's own noise at U. -/
def coreOut (t i : Fin k) (w : c.Base) : Space n :=
  H.signal (fun j => tx (.E t j) w) i + w.2 (.U t i)

theorem measurable_coreOut (t i : Fin k) : Measurable (coreOut H G g c t i) :=
  (Finset.measurable_fun_sum _ fun j _ =>
    ((N).measurable_transmit c (.E t j)).const_smul (H.gain i j : ℝ)).add
      ((measurable_pi_apply (Node.U t i)).comp measurable_snd)

/-- The observation at J with the contribution of W removed. -/
def residualJ (w : c.Base) : Space n := scale (G.l : ℝ) (tx .X) w + w.2 .J

theorem measurable_residualJ : Measurable (residualJ H G g c) :=
  (((N).measurable_transmit c .X).const_smul (G.l : ℝ)).add
    ((measurable_pi_apply Node.J).comp measurable_snd)

def observations (w : c.Base) : Obs k k → Label n
  | .a t i => labels H G g c t w i
  | .b t i => ((N).observed c (.B t i) w, w.2 (.H t i), w.2 (.L t i))
  | .v t i => (coreOut H G g c t i w, 0, 0)
  | .d t i => ((N).observed c (.D t i) w, 0, 0)
  | .l t i => ((N).observed c (.Lout t i) w, 0, 0)
  | .j => ((N).observed c .W w, w.2 .Y, residualJ H G g c w)
  | .z => ((N).observed c .Z w, 0, 0)

theorem measurable_observations : Measurable (observations H G g c) := by
  apply Measurable.of_eval
  intro o
  cases o with
  | a t i => exact (measurable_pi_apply i).comp (measurable_labels H G g c t)
  | b t i =>
    exact ((N).measurable_observed c (.B t i)).prodMk
      (((measurable_pi_apply (Node.H t i)).comp measurable_snd).prodMk
        ((measurable_pi_apply (Node.L t i)).comp measurable_snd))
  | v t i => exact (measurable_coreOut H G g c t i).prodMk measurable_const
  | d t i => exact ((N).measurable_observed c (.D t i)).prodMk measurable_const
  | l t i => exact ((N).measurable_observed c (.Lout t i)).prodMk measurable_const
  | j =>
    exact ((N).measurable_observed c .W).prodMk
      (((measurable_pi_apply Node.Y).comp measurable_snd).prodMk (measurable_residualJ H G g c))
  | z => exact ((N).measurable_observed c .Z).prodMk measurable_const

/-- The entrance cut keeps W and the noise at Y at the common vertex. -/
def gateTruncate (x : Obs k k → Label n) : Obs k k → Label n
  | .j => ((x .j).1, (x .j).2.1, 0)
  | o => x o

theorem measurable_gateTruncate : Measurable (gateTruncate (k := k) (n := n)) := by
  apply Measurable.of_eval
  intro o
  cases o <;> try exact measurable_pi_apply _
  have hj : Measurable (fun x : Obs k k → Label n => x .j) := measurable_pi_apply _
  exact hj.fst.prodMk (hj.snd.fst.prodMk measurable_const)

def gateObs (w : c.Base) : Obs k k → Label n := gateTruncate (observations H G g c w)

theorem measurable_gateObs : Measurable (gateObs H G g c) :=
  measurable_gateTruncate.comp (measurable_observations H G g c)

def law := c.baseLaw.map (observations H G g c)

def gateLaw := c.baseLaw.map (gateObs H G g c)

instance law_probability : IsProbabilityMeasure (law H G g c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observations H G g c).aemeasurable).mpr
    inferInstance

instance gateLaw_probability : IsProbabilityMeasure (gateLaw H G g c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gateObs H G g c).aemeasurable).mpr
    inferInstance

theorem gateLaw_eq_map : gateLaw H G g c = (law H G g c).map gateTruncate := by
  unfold gateLaw law
  rw [Measure.map_map measurable_gateTruncate (measurable_observations H G g c)]
  rfl

abbrev project (S : Set (Obs k k)) (w : c.Base) := KL.pick S (observations H G g c w)

abbrev gateProject (S : Set (Obs k k)) (w : c.Base) := KL.pick S (gateObs H G g c w)

theorem measurable_project (S : Set (Obs k k)) : Measurable (project H G g c S) :=
  (KL.measurable_pick S).comp (measurable_observations H G g c)

theorem measurable_gateProject (S : Set (Obs k k)) : Measurable (gateProject H G g c S) :=
  (KL.measurable_pick S).comp (measurable_gateObs H G g c)

abbrev FiniteTC : Prop := klDiv (law H G g c) (KL.product (law H G g c)) ≠ ∞

/-- Singleton rates used in the full entropy profile. -/
def marginal : Obs k k → ℝ
  | .a t i => output c.baseLaw (scale (G.e : ℝ) (tx (.rootA t i)))
  | .b t i => output c.baseLaw (scale (G.dg : ℝ) (tx (.rootB t i)))
  | .l t i => output c.baseLaw (scale (G.e : ℝ) (tx (.L t i)))
  | .d t i => coherentOutputGain c.baseLaw
      (scale (G.dg : ℝ) (tx (.H t i))) (scale (G.dg : ℝ) (tx (.U t i)))
  | .z => output c.baseLaw (mix (G.l : ℝ) (G.mu : ℝ) (tx .X) (tx .Y))
  | _ => 0

end Networks.Exact.Phys
