import Networks.LupinHeat
import Networks.LupinMatrix
import Networks.LupinLoss

/-!
# Draft small-signal comparison after the clipping bounds

The graph sums use ordinary traces. Each ordered edge is counted once.
The clipping and pre-clipping loss bounds enter as explicit hypotheses.
-/

noncomputable section

open scoped BigOperators
open Matrix

namespace Networks.Lupin

variable {V d : Type} [Fintype V] [Fintype d] [DecidableEq d]

/-- Incoming covariance at a vertex, with one term per directed link. -/
def incomingCovariance (incoming : V → Finset V) (ξ : ℝ)
    (C : V → Matrix d d ℝ) (i : V) : Matrix d d ℝ :=
  ξ • ∑ j ∈ incoming i, C j

omit [Fintype V] [Fintype d] [DecidableEq d] in
theorem incomingCovariance_posSemidef (incoming : V → Finset V) {ξ : ℝ}
    (hξ : 0 ≤ ξ) {C : V → Matrix d d ℝ} (hC : ∀ i, (C i).PosSemidef) (i : V) :
    (incomingCovariance incoming ξ C i).PosSemidef := by
  classical
  unfold incomingCovariance
  apply PosSemidef.smul _ hξ
  induction incoming i using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (PosSemidef.zero : (0 : Matrix d d ℝ).PosSemidef)
  | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (hC j).add ih

/-- Ordinary trace overlap, evaluated on every incoming edge. -/
def edgeTrace (incoming : V → Finset V) (C : V → Matrix d d ℝ) : ℝ :=
  ∑ i, ∑ j ∈ incoming i, (C i * C j).trace

omit [Fintype V] [DecidableEq d] in
theorem trace_incomingCovariance (incoming : V → Finset V) (ξ : ℝ)
    (C : V → Matrix d d ℝ) (i : V) :
    (C i * incomingCovariance incoming ξ C i).trace =
      ξ * ∑ j ∈ incoming i, (C i * C j).trace := by
  simp only [incomingCovariance, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_sum,
    trace_sum]

/-- Within-pair loss in the clipped covariance comparison. -/
def draftDormant (T : ℝ) (C S P : V → Matrix d d ℝ) : ℝ :=
  ∑ i, (T * (((1 - P i) * C i).trace + (P i * S i).trace) + (C i * S i).trace)

private theorem complement_threshold_posSemidef (T : ℝ) {C : Matrix d d ℝ}
    (hC : C.PosSemidef) : (1 - thresholdAt T hC).PosSemidef := by
  obtain ⟨htr, hid⟩ := thresholdAt_projector T hC
  have he : (1 - thresholdAt T hC)ᴴ * (1 - thresholdAt T hC) =
      1 - thresholdAt T hC := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, htr,
      sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hid, sub_self, sub_zero]
  rw [← he]
  exact posSemidef_conjTranspose_mul_self _

theorem draftDormant_nonneg {T : ℝ} (hT : 0 ≤ T) {C S : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef) :
    0 ≤ draftDormant T C S (fun i => thresholdAt T (hC i)) := by
  exact Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg hT (add_nonneg
      (trace_product_nonneg (complement_threshold_posSemidef T (hC i)) (hC i))
      (trace_product_nonneg (thresholdAt_psd T (hC i)) (hS i))))
      (trace_product_nonneg (hC i) (hS i))

theorem draft_edgeTrace_le (incoming : V → Finset V) {T : ℝ} (hT : 0 ≤ T)
    {C : V → Matrix d d ℝ} (hC : ∀ i, (C i).PosSemidef) :
    T ^ 2 * edgeTrace incoming (fun i => thresholdAt T (hC i)) ≤
      4 * edgeTrace incoming C := by
  simp only [edgeTrace, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    thresholdAt_overlap hT (hC i) (hC j)

/-- Exact endpoint part of the small-signal spectral comparison. -/
def draftEndpoint (r : ℝ) (c z : V → ℝ) (P : V → Matrix d d ℝ) : ℝ :=
  ∑ i, (phi (c i / r) * (P i).trace + phi (z i) * (Fintype.card d - (P i).trace))

/-- The covariance score after clipping and replacing interference by the
lower covariance bound. -/
def draftClippedScore (incoming : V → Finset V) (r t ξ κ : ℝ) (c z : V → ℝ)
    (C S : V → Matrix d d ℝ) : ℝ :=
  ∑ i, gaussianScore r (1 / (r + c i)) (1 / (1 + z i)) (C i) (S i)
    ((κ * t) • (S i + incomingCovariance incoming ξ C i))

theorem draft_clipped_sum (incoming : V → Finset V) {r t ξ κ T γ Q : ℝ} {c z : V → ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 1000000) (hξ : 0 ≤ ξ)
    (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 49 / 100 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr : r = 1 - γ * t) (hT : 0 < T) (hT₁ : T ≤ 1 / 100)
    (hcT : ∀ i, |c i / r - T| ≤ t ^ 2 * T) (hzT : ∀ i, |z i - T| ≤ t ^ 2 * T)
    {C S : V → Matrix d d ℝ} (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (hcap : ∀ i, ((1 / 10 : ℝ) • 1 - (C i + S i)).PosSemidef)
    (hnoise : ∀ i, ((t * Q) • 1 -
      (κ * t) • (S i + incomingCovariance incoming ξ C i)).PosSemidef) :
    let P := fun i => thresholdAt T (hC i)
    draftClippedScore incoming r t ξ κ c z C S ≤
      draftEndpoint r c z P - (t / 256) * (draftDormant T C S P + ξ * edgeTrace incoming C) := by
  intro P
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    draft_score_le ht ht₁ hQ₀ hQ₁ hκ hγ₀ hγ₁ hr hT hT₁ (hcT i) (hzT i)
      (hC i) (hS i) (incomingCovariance_posSemidef incoming hξ hC i) (hcap i) (hnoise i))
  refine h.trans_eq ?_
  simp only [draftEndpoint, draftDormant, edgeTrace, P, trace_incomingCovariance, add_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-- The absolute coefficient available after the heat, clipping and
small-signal covariance losses are combined. -/
def draftLossCoeff (heat clip : ℝ) : ℝ := LupinLoss.commonLoss heat clip (1 / 256)

/-- Absorb the heat remainder at the small-signal scale. The matrix bound
is the conclusion of `draft_clipped_sum`. The two clipping hypotheses
record the full Gaussian score gain and the old leakage estimate. -/
theorem draft_compare_of_losses (incoming : V → Finset V) {r t ξ T : ℝ}
    {c z : V → ℝ} {C S : V → Matrix d d ℝ}
    (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    {score gaussian clipped D w F heat clip e M depCost : ℝ}
    (ht : 0 ≤ t) (hξ : 0 ≤ ξ) (hT : 0 ≤ T)
    (hD : 0 ≤ D) (hw : 0 ≤ w) (hheat : 0 < heat) (hclip : 0 < clip) (he : 0 ≤ e)
    (hsmall : e * M ≤ draftLossCoeff heat clip / 2)
    (hscore : score ≤ gaussian - heat * D + e * F + depCost)
    (hclipping : gaussian ≤ clipped - clip * w)
    (hclipped :
      let P := fun i => thresholdAt T (hC i)
      clipped ≤ draftEndpoint r c z P -
        (t / 256) * (draftDormant T C S P + ξ * edgeTrace incoming C))
    (hbudget :
      let P := fun i => thresholdAt T (hC i)
      F ≤ M * (D + w + t * (draftDormant T C S P + ξ * edgeTrace incoming C))) :
    let P := fun i => thresholdAt T (hC i)
    score ≤ draftEndpoint r c z P -
      (draftLossCoeff heat clip / 8 * t * ξ * T ^ 2) * edgeTrace incoming P + depCost := by
  intro P
  let m := draftLossCoeff heat clip
  let L := draftDormant T C S P + ξ * edgeTrace incoming C
  have hm : 0 ≤ m := (LupinLoss.commonLoss_pos hheat hclip (by norm_num)).le
  have hdormant : 0 ≤ draftDormant T C S P := draftDormant_nonneg hT hC hS
  have hedges : 0 ≤ edgeTrace incoming C := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => trace_product_nonneg (hC i) (hC j)
  have hL : 0 ≤ L := add_nonneg hdormant (mul_nonneg hξ hedges)
  have hB : 0 ≤ D + w + t * L := by positivity
  have hf : e * F ≤ m / 2 * (D + w + t * L) := by
    calc
      _ ≤ e * (M * (D + w + t * L)) := mul_le_mul_of_nonneg_left hbudget he
      _ = (e * M) * (D + w + t * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hB
  have hmHeat : m ≤ heat := min_le_left _ _
  have hmClip : m ≤ clip := (min_le_right _ _).trans (min_le_left _ _)
  have hmCov : m ≤ 1 / 256 := (min_le_right _ _).trans (min_le_right _ _)
  have hcost : m * (D + w + t * L) ≤ heat * D + clip * w + (t / 256) * L := by
    have h₁ := mul_le_mul_of_nonneg_right hmHeat hD
    have h₂ := mul_le_mul_of_nonneg_right hmClip hw
    have h₃ := mul_le_mul_of_nonneg_right hmCov (mul_nonneg ht hL)
    linarith only [h₁, h₂, h₃]
  have hclipped' : clipped ≤ draftEndpoint r c z P - (t / 256) * L := hclipped
  have hbound : score ≤ draftEndpoint r c z P - m / 2 * (D + w + t * L) + depCost := by
    linarith only [hscore, hclipping, hclipped', hcost, hf]
  have hreserve : (m / 8 * t * ξ * T ^ 2) * edgeTrace incoming P ≤
      m / 2 * (D + w + t * L) := by
    have hgraph := mul_le_mul_of_nonneg_left (draft_edgeTrace_le incoming hT hC)
      (show 0 ≤ m / 8 * t * ξ by positivity)
    dsimp only [L]
    linarith only [hgraph, mul_nonneg hm hD, mul_nonneg hm hw,
      mul_nonneg (mul_nonneg hm ht) hdormant]
  exact hbound.trans (by linarith only [hreserve])

/-- Combine the local heat and clipped matrix comparisons with the two
clipping bounds. All error coefficients are independent of dimension
and the number of vertices. The neighborhood dependence bound is an
input, as are the pointwise Gaussian estimates in `LupinHeat.Local`. -/
theorem draft_compare_of_heat_clipping (incoming : V → Finset V)
    {r t ξ κ T γ Q θ ε σ C₀ A Δ TC heat clip M : ℝ} {c z : V → ℝ}
    {X : V → LupinHeat.Vertex} {B F D : V → ℝ}
    {C S : V → Matrix d d ℝ} (hC : ∀ i, (C i).PosSemidef) (hS : ∀ i, (S i).PosSemidef)
    (ht : 0 < t) (ht₁ : t ≤ 1 / 1000000) (hξ : 0 ≤ ξ)
    (hQ₀ : 0 ≤ t * Q) (hQ₁ : t * Q ≤ 1 / 100)
    (hκ : 99 / 100 ≤ κ) (hγ₀ : 49 / 100 ≤ γ) (hγ₁ : γ ≤ 51 / 100)
    (hr : r = 1 - γ * t) (hT : 0 < T) (hT₁ : T ≤ 1 / 100)
    (hcT : ∀ i, |c i / r - T| ≤ t ^ 2 * T) (hzT : ∀ i, |z i - T| ≤ t ^ 2 * T)
    (hcap : ∀ i, ((1 / 10 : ℝ) • 1 - (C i + S i)).PosSemidef)
    (hnoise : ∀ i, ((t * Q) • 1 -
      (κ * t) • (S i + incomingCovariance incoming ξ C i)).PosSemidef)
    (hθ : 0 < θ) (hθt : θ * t ≤ 1) (htε : t ≤ ε) (hξε : ξ ≤ ε) (hε₁ : ε ≤ 1)
    (hσ₀ : 0 < σ) (hσ₁ : σ ^ 2 ≤ 1) (hC₀ : 0 ≤ C₀)
    (hheat : 0 < heat) (hheat₂ : heat ≤ 2) (hheatA : heat * A ≤ 33 / 100)
    (hclip : 0 < clip) (he₀ : ∀ i, 0 ≤ (X i).e)
    (hsmall : LupinHeat.localCost θ C₀ * ε * M ≤ draftLossCoeff heat clip / 2)
    (htc : ∑ i, D i ≤ (Δ + 1) * TC)
    (hloc : ∀ i, LupinHeat.Local (X i) θ t ε ξ σ C₀ A (B i) (F i) (D i))
    (hclipping : (∑ i, (X i).gaussian) ≤
      draftClippedScore incoming r t ξ κ c z C S - clip * ∑ i, (X i).w)
    (hbudget :
      let P := fun i => thresholdAt T (hC i)
      (∑ i, F i) ≤ M * ((∑ i, ((X i).d + t * (X i).e)) + (∑ i, (X i).w) +
        t * (draftDormant T C S P + ξ * edgeTrace incoming C))) :
    let P := fun i => thresholdAt T (hC i)
    (∑ i, (X i).score) ≤ draftEndpoint r c z P -
      (draftLossCoeff heat clip / 8 * t * ξ * T ^ 2) * edgeTrace incoming P +
      (LupinHeat.localCost θ C₀ + C₀) * (Δ + 1) * TC / σ ^ 2 := by
  have hD : 0 ≤ ∑ i, ((X i).d + t * (X i).e) := Finset.sum_nonneg fun i _ =>
    add_nonneg (hloc i).d0 (mul_nonneg ht.le (he₀ i))
  have hw : 0 ≤ ∑ i, (X i).w := Finset.sum_nonneg fun i _ => (hloc i).w0
  have hε := ht.trans_le htε
  have he : 0 ≤ LupinHeat.localCost θ C₀ * ε := by
    unfold LupinHeat.localCost
    positivity
  have hscore := LupinHeat.heatScore hθ ht hθt htε hξε hε₁ hσ₀ hσ₁ hC₀ hheat.le hheat₂
    hheatA htc hloc
  have hclipped := draft_clipped_sum incoming ht ht₁ hξ hQ₀ hQ₁ hκ hγ₀ hγ₁ hr
    hT hT₁ hcT hzT hC hS hcap hnoise
  exact draft_compare_of_losses incoming hC hS ht.le hξ hT.le hD hw hheat hclip he hsmall
    hscore hclipping hclipped hbudget

end Networks.Lupin
