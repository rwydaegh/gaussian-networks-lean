import Networks.HeatAverageDefs
import Networks.HeatConstants

/-! Ordinary traces and normalized projection rewards. The input prices
are restored only after the finite classes have been averaged. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Expansion.Projection

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

omit [Fintype V] [DecidableEq V] in
def firstContact (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V) : ℝ :=
  physicalR l * draftFirstSNR (p i) (x i)

omit [Fintype V] [DecidableEq V] in
def secondContact (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V) : ℝ :=
  draftSecondSNR l (p i) (x i)

omit [Fintype V] [DecidableEq V] in
theorem firstContact_div (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V) :
    firstContact l p x i / physicalR l = draftFirstSNR (p i) (x i) := by
  rw [firstContact, mul_div_cancel_left₀ _ (physicalR_pos l).ne']

omit [Fintype V] [DecidableEq V] in
theorem firstContact_price (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V) :
    1 / (physicalR l + firstContact l p x i) = draftPriceA l (p i) (x i) := by
  rw [draftPriceA, firstContact, mul_add, mul_one]

omit [Fintype V] [DecidableEq V] in
theorem secondContact_price (l : Links) (p : V → DraftPower) (x : V → ℝ) (i : V) :
    1 / (1 + secondContact l p x i) = draftPriceB l (p i) (x i) := rfl

theorem sum_incoming (E : Finset (V × V)) (f : V → V → ℝ) :
    (∑ i, ∑ j ∈ incoming E i, f j i) = ∑ e ∈ E, f e.1 e.2 := by
  simp only [incoming, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hE : E = Finset.univ.filter (fun e => e ∈ E) := by ext; simp
  conv_rhs => rw [hE, Finset.sum_filter, Fintype.sum_prod_type]

theorem edgeTrace_eq (hn : 0 < n) (E : Finset (V × V)) (P : V → Assignment (Fin n)) :
    edgeTrace (incoming E) (fun i => (P i).val) =
      (n : ℝ) * Expansion.loss E overlap P := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold edgeTrace
  rw [sum_incoming E (fun j i => ((P i).val * (P j).val).trace), Expansion.loss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [overlap, Capacity.Edge.tau, Fintype.card_fin, mul_div_cancel₀ _ hn'.ne',
    Matrix.trace_mul_comm]

omit [DecidableEq V] in
theorem draftEndpoint_eq (hn : 0 < n) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (P : V → Assignment (Fin n)) :
    draftEndpoint (physicalR l) (firstContact l p x) (secondContact l p x)
      (fun i => (P i).val) =
    (n : ℝ) * ∑ i, (rank (P i) * phi (draftFirstSNR (p i) (x i)) +
      (1 - rank (P i)) * phi (draftSecondSNR l (p i) (x i))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [draftEndpoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [firstContact_div, secondContact, rank, Capacity.Edge.tau, Fintype.card_fin]
  field_simp

theorem contactReward_eq (hn : 0 < n) (E : Finset (V × V)) (l : Links) (p : V → DraftPower)
    (x : V → ℝ) (κ : ℝ) (P : V → Assignment (Fin n)) :
    (n : ℝ) * contactReward E l p x κ P =
      draftEndpoint (physicalR l) (firstContact l p x) (secondContact l p x)
        (fun i => (P i).val) - κ * edgeTrace (incoming E) (fun i => (P i).val) := by
  rw [contactReward, edgeTrace_eq hn, draftEndpoint_eq hn]
  ring

/- Thresholds obtained from the clipped first covariances live in the
original time dimension, even when some of the matrices are singular. -/
omit [Fintype V] [DecidableEq V] in
def projections (T : ℝ) {C : V → Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i, (C i).PosSemidef) (i : V) : Assignment (Fin n) :=
  ⟨thresholdAt T (hC i), thresholdAt_projector T (hC i)⟩

end Networks.Heat
