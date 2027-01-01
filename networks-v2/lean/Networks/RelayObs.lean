import Networks.Topology
import Networks.Accounting
import Networks.RelayBridge
import Networks.AccountingKL

/-!
Transfer from an interference channel with a dependence estimate to the
single-message scalar relay network. All rates are in nats per use.
The finite-block hypotheses in this file concern the laws of the actual
relay code. They allow correlated inputs to the different copies of the core.
-/

noncomputable section

namespace Networks.Parity

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {m k n : ℕ} (H : ScalarIC (Fin k)) (aux : Gains m (Fin k))

/-- The two analog gains are rational and independent of the rate vector. -/
abbrev physical := channel H aux (2 ^ k) (1 / 4)

variable (c : RelayCode (Node m (Fin k)) n)
local notation "N" => physical H aux

section Row

/-- Include the private noise at E in its own gate's label. No other cell
receives this noise. Each core transmitter is deterministic given this pair. -/
abbrev Label (n : ℕ) := Space n × Space n

def labels (a : Fin m) (w : c.Base) (i : Fin k) : Label n :=
  ((N).observed c (.A a i) w, w.2 (.E a i))

def encoder (a : Fin m) (i : Fin k) (l : Label n) : Space n :=
  c.relay (.E a i) ((aux.AtoE a i : ℝ) • c.relay (.A a i) l.1 + l.2)

def labelLaw (a : Fin m) := c.baseLaw.map (labels H aux c a)

theorem measurable_labels (a : Fin m) : Measurable (labels H aux c a) :=
  Measurable.of_eval fun i => ((N).measurable_observed c (.A a i)).prodMk
    ((measurable_pi_apply (Node.E a i)).comp measurable_snd)

theorem measurable_encoder (a : Fin m) (i : Fin k) : Measurable (encoder aux c a i) :=
  (c.measurable_relay (.E a i)).comp
    ((((c.measurable_relay (.A a i)).comp measurable_fst).const_smul (aux.AtoE a i : ℝ)).add measurable_snd)

instance labelLaw_probability (a : Fin m) : IsProbabilityMeasure (labelLaw H aux c a) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_labels H aux c a).aemeasurable).mpr
    inferInstance

theorem encoder_eq_transmit (a : Fin m) (i : Fin k) (w : c.Base) :
    encoder aux c a i (labels H aux c a w i) = (N).transmit c (.E a i) w := by
  unfold physical
  rw [RelayChannel.transmit_eq, observed_E]
  dsimp only
  rw [RelayChannel.transmit_eq]
  rfl

/-- The dependence theorem uses the actual expected energy. There is no
conditioning on common randomness that could invalidate the power bound. -/
theorem row_average (hUnit : ∀ i, H.power i = 1) (hp : (N).average c) (a : Fin m) :
    H.average (labelLaw H aux c a) (encoder aux c a) := by
  intro i
  have hm : Measurable (fun x : Fin k → Label n => ‖encoder aux c a i (x i)‖ ^ 2) :=
    ((measurable_encoder aux c a i).comp (measurable_pi_apply i)).norm.pow_const 2
  have hl := (measurable_labels H aux c a).aemeasurable (μ := c.baseLaw)
  have he := hp.2 (.E a i)
  unfold labelLaw
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable hl).mpr
    simpa only [Function.comp_def, encoder_eq_transmit] using he.1
  · rw [integral_map hl hm.aestronglyMeasurable, hUnit, Rat.cast_one, mul_one]
    simpa only [encoder_eq_transmit] using he.2

/-- Remove the high-gain broadcasts from U. The single receiver noise
stays in this observation. -/
def coreOut (a : Fin m) (i : Fin k) (w : c.Base) : Space n :=
  H.signal (fun t => (N).transmit c (.E a t) w) i + w.2 (.U a i)

theorem measurable_coreOut (a : Fin m) (i : Fin k) : Measurable (coreOut H aux c a i) :=
  (Finset.measurable_fun_sum _ fun t _ =>
    ((N).measurable_transmit c (.E a t)).const_smul (H.gain i t : ℝ)).add
      ((measurable_pi_apply (Node.U a i)).comp measurable_snd)

open Accounting

/-- Both A and B have an independent second coordinate. The private noises
at E and H turn downstream processing into deterministic maps. Other
coordinates are padded with a constant to use a common measurable space. -/
def observations (w : c.Base) : Obs m k → Label n
  | .a a i => labels H aux c a w i
  | .b a i => ((N).observed c (.B a i) w, w.2 (.H a i))
  | .v a i => (coreOut H aux c a i w, 0)
  | .d a i => ((N).observed c (.D a i) w, 0)
  | .l a i => ((N).observed c (.F a i) w, 0)
  | .j => ((N).observed c .J w, 0)
  | .z => ((N).observed c .Z w, 0)

theorem measurable_observations : Measurable (observations H aux c) := by
  apply Measurable.of_eval
  intro o
  cases o with
  | a a i => exact (measurable_pi_apply i).comp (measurable_labels H aux c a)
  | b a i =>
    exact ((N).measurable_observed c (.B a i)).prodMk
      ((measurable_pi_apply (Node.H a i)).comp measurable_snd)
  | v a i => exact (measurable_coreOut H aux c a i).prodMk measurable_const
  | d a i => exact ((N).measurable_observed c (.D a i)).prodMk measurable_const
  | l a i => exact ((N).measurable_observed c (.F a i)).prodMk measurable_const
  | j => exact ((N).measurable_observed c .J).prodMk measurable_const
  | z => exact ((N).measurable_observed c .Z).prodMk measurable_const

def law := c.baseLaw.map (observations H aux c)

instance law_probability : IsProbabilityMeasure (law H aux c) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_observations H aux c).aemeasurable).mpr
    inferInstance

abbrev project (X : Set (Obs m k)) (w : c.Base) := KL.pick X (observations H aux c w)

theorem measurable_project (X : Set (Obs m k)) : Measurable (project H aux c X) :=
  (KL.measurable_pick X).comp (measurable_observations H aux c)

end Row
end Networks.Parity
