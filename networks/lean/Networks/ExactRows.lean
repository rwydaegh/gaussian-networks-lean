import Networks.ExactAccounting
import Networks.CoreModel

/-!
The correlated-input estimate is applied to the label law in each row.
The other entropy accounts depend only on the physical relay construction.
-/

noncomputable section

namespace Networks.Exact

open Accounting MeasureTheory
open scoped ENNReal

variable {k n : ℕ}

/-- The row's joint label law, its individual encoders, and the identities
relating the associated Gaussian experiments to the accounting profile. -/
structure RowWitness (H : ScalarIC (Fin k)) (n : ℕ)
    (P : Profile (Obs k k)) (t : Fin k) where
  labels : Fin k → Type
  [measurableLabels : ∀ i, MeasurableSpace (labels i)]
  [standardLabels : ∀ i, StandardBorelSpace (labels i)]
  law : Measure ((i : Fin k) → labels i)
  [probabilityLaw : IsProbabilityMeasure law]
  encoder : (i : Fin k) → labels i → Letters.Channel.Space n
  measurableEncoder : ∀ i, Measurable (encoder i)
  average : H.average law encoder
  finiteTC : ScalarIC.totalCorrelation law ≠ ∞
  info_eq : ∀ i, P.info (A t i) (V t i) = (H.info law encoder i).toReal / (n : ℝ)
  rowTC_eq : rowTC P t = (ScalarIC.totalCorrelation law).toReal / (n : ℝ)

attribute [instance] RowWitness.measurableLabels RowWitness.standardLabels RowWitness.probabilityLaw

variable {H : ScalarIC (Fin k)} {P : Profile (Obs k k)} {t : Fin k} {C K : ℝ}

/-- Divide the core bound for the entire block by the block length. -/
theorem RowWitness.bound (h : RowWitness H n P t) (hn : 0 < n)
    (hprice : H.DependencePrice C K) :
    (∑ i, P.info (A t i) (V t i)) ≤ C + K * rowTC P t := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb := hprice.real hn h.law h.encoder h.measurableEncoder h.average h.finiteTC
  calc
    (∑ i, P.info (A t i) (V t i)) = (∑ i, (H.info h.law h.encoder i).toReal) / (n : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => h.info_eq i
    _ ≤ ((n : ℝ) * C + K * (ScalarIC.totalCorrelation h.law).toReal) / (n : ℝ) :=
      div_le_div_of_nonneg_right hb hn'.le
    _ = C + K * rowTC P t := by
      rw [h.rowTC_eq, add_div, mul_comm (n : ℝ) C, mul_div_cancel_right₀ _ hn'.ne',
        mul_div_assoc]

/-- The non-core accounts of a finite relay code, together with a
realization of the core experiment for each row. -/
structure PhysicalAccounts (H : ScalarIC (Fin k)) (n : ℕ) (P : Profile (Obs k k))
    (a d w J F R T₁ : ℝ) : Prop where
  entrance : R ≤ baseRate k a d + w - T₁
  entranceIncrement : total P - T₁ ≤ J
  thirdCut : R ≤ P.H gatesAB + 2 * deficit P d + F
  destCut : R ≤ P.H (dest ∪ Z)
  boundA : ∀ t i, P.H (A t i) ≤ a
  boundB : ∀ t i, P.H (B t i) ≤ d
  boundL : ∀ t i, P.H (L t i) ≤ a
  boundD : ∀ t i, P.H (D t i) ≤ d
  boundZ : P.H Z ≤ F
  cell : ∀ t i, d - 5 * (d - P.H (D t i)) ≤ P.info (A t i ∪ B t i) (V t i ∪ W t i)
  markov : ∀ t i, P.info (row t ∪ V t i) side = P.info (row t) side
  rows : ∀ t, Nonempty (RowWitness H n P t)

/-- The same dependence-price hypothesis supplies the core bound in
every copy. -/
theorem PhysicalAccounts.toInputs {a d w J F R T₁ : ℝ}
    (h : PhysicalAccounts H n P a d w J F R T₁) (hn : 0 < n)
    (hprice : H.DependencePrice C K) : AccountingInputs P a d C K w J F R T₁ where
  entrance := h.entrance
  entranceIncrement := h.entranceIncrement
  thirdCut := h.thirdCut
  destCut := h.destCut
  boundA := h.boundA
  boundB := h.boundB
  boundL := h.boundL
  boundD := h.boundD
  boundZ := h.boundZ
  cell := h.cell
  markov := h.markov
  core t := by
    obtain ⟨experiment⟩ := h.rows t
    exact experiment.bound hn hprice

end Networks.Exact
