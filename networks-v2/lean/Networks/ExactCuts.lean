import Networks.ExactPower
import Networks.ExactRows
import Networks.ExactTopology

/-!
Physical information identities still needed for the new topology.
These statements concern the transmissions of an arbitrary relay code.
The Gaussian power bounds and the coherent prediction losses are proved
below from these identities and the expected-power budgets.
-/

noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel Letters.ScoreTest
open Networks.Accounting (Profile Obs total deficit dest row side A B V W L Z)

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c
local notation "law₀" => c.baseLaw
local notation "RH" => fun t i => scale (G.dg : ℝ) (tx (Node.H t i))
local notation "RU" => fun t i => scale (G.dg : ℝ) (tx (Node.U t i))
local notation "branch" => output law₀ (scale (g : ℝ) (tx Node.rootBranch))
local notation "R" => RelayChannel.messageInfo (channel H G g) c / (n : ℝ)

/-- The three cuts are stated before the power and prediction estimates.
The J increment is compared with the entropy of λX plus fresh noise
conditioned on Y, since J and Y are conditionally independent given W.
The side-information vertex of the profile represents the pair (W,J). -/
structure ObservationFacts (P : Profile (Obs k k)) (T₁ : ℝ) : Prop where
  entrance : R ≤ (∑ t, ∑ i, P.H (A t i)) + (∑ t, ∑ i, P.H (B t i)) +
    output law₀ (scale (G.b : ℝ) (tx .rootW)) - T₁ + branch
  increment : total P - T₁ ≤ givenY law₀ G.l (tx .X) (tx .Y)
  third : R ≤ P.H gatesAB +
    (∑ t, ∑ i, coherentLeftGain law₀ ((RH) t i) ((RU) t i)) + P.H Z + branch
  destination : R ≤ P.H (dest ∪ Z) + branch
  atA : ∀ t i, P.H (A t i) = output law₀ (scale (G.e : ℝ) (tx (.rootA t i)))
  atB : ∀ t i, P.H (B t i) = output law₀ (scale (G.dg : ℝ) (tx (.rootB t i)))
  atL : ∀ t i, P.H (L t i) = output law₀ (scale (G.e : ℝ) (tx (.L t i)))
  atD : ∀ t i, P.H (Accounting.D t i) = coherentOutputGain law₀ ((RH) t i) ((RU) t i)
  atZ : P.H Z = output law₀ (mix G.l G.mu (tx .X) (tx .Y))
  data : ∀ t i, info law₀ ((RH) t i) ((RU) t i) ≠ ⊤ ∧
    (info law₀ ((RH) t i) ((RU) t i)).toReal / n ≤ P.info (A t i ∪ B t i) (V t i ∪ W t i)
  markov : ∀ t i, P.info (row t ∪ V t i) side = P.info (row t) side
  rows : ∀ t, Nonempty (RowWitness H n P t)

private theorem tx_bound (hn : 0 < n) (hp : (N).average c) (v : Node k (Fin k)) :
    wordPower law₀ n (tx v) ≤ 1 :=
  (div_le_iff₀ (by exact_mod_cast hn)).mpr (by simpa using (hp.2 v).2)

private theorem scaled_bound (hn : 0 < n) (hp : (N).average c) (v : Node k (Fin k)) (l : ℝ) :
    wordPower law₀ n (scale l (tx v)) ≤ l^2 := by
  rw [scale_power]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (tx_bound H G g c hn hp v) (sq_nonneg l)

private theorem link_bound (hn : 0 < n) (hp : (N).average c) (v : Node k (Fin k)) (l : ℝ) :
    output law₀ (scale l (tx v)) ≤ D l := by
  have hm : Measurable (scale l (tx v)) := ((N).measurable_transmit c v).const_smul l
  have he := scale_energy l (hp.2 v).1
  have h0 := wordPower_nonneg (μ := law₀) (n := n) (by positivity) (scale l (tx v))
  unfold output D
  apply (gaussianSmoothedGain_le hn hm he).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  linarith only [scaled_bound H G g c hn hp v l]

private theorem matrix_cap {x : Fin k → Fin k → ℝ} {a : ℝ} (h : ∀ t i, x t i ≤ a) :
    (∑ t, ∑ i, x t i) ≤ (k : ℝ) * k * a := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    Finset.sum_le_sum (s := Finset.univ) fun i _ => h t i
  simpa [mul_assoc] using hsum

set_option maxHeartbeats 1500000 in
theorem physical_accounts (hn : 0 < n) (hp : (N).average c)
    (hl : 0 < (G.l : ℝ)) (hu : 0 < (G.mu : ℝ)) (hd : (G.dg : ℝ)^2 ≤ 1)
    {P : Profile (Obs k k)} {T₁ : ℝ} (h : ObservationFacts H G g c P T₁) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, PhysicalAccounts H n P (D G.e) (D G.dg) (D G.b)
      (j G.l p) (f G.l G.mu p) (R - D g) T₁ := by
  have hm := (N).measurable_transmit c
  have hpow := tx_bound H G g c hn hp
  have hg := link_bound H G g c hn hp .rootBranch g
  have hw := link_bound H G g c hn hp .rootW G.b
  obtain ⟨p, hp', hj, hf⟩ := common_split hl hu hn (hm .X) (hm .Y) (hp.2 _).1 (hp.2 _).1
    (hpow _) (hpow _)
  have hz : P.H Z ≤ f G.l G.mu p := h.atZ.trans_le hf
  have ha (t i : Fin k) : P.H (A t i) ≤ D G.e :=
    (h.atA t i).trans_le (link_bound H G g c hn hp _ _)
  have hb (t i : Fin k) : P.H (B t i) ≤ D G.dg :=
    (h.atB t i).trans_le (link_bound H G g c hn hp _ _)
  have hs (v : Node k (Fin k)) : Measurable (scale (G.dg : ℝ) (tx v)) :=
    (hm v).const_smul (G.dg : ℝ)
  have hs' (v : Node k (Fin k)) := scale_energy (G.dg : ℝ) (hp.2 v).1
  have hsb (v : Node k (Fin k)) := scaled_bound H G g c hn hp v G.dg
  have hcell (t i : Fin k) := prediction hd hn (hs (.H t i)) (hs (.U t i))
    (hs' _) (hs' _) (hsb _) (hsb _)
  refine ⟨p, hp', ?_, h.increment.trans hj, ?_, ?_, ha, hb, ?_, ?_, hz, ?_, h.markov, h.rows⟩
  · unfold baseRate
    linarith only [h.entrance, hg, hw, matrix_cap ha, matrix_cap hb]
  · have hleft : (∑ t, ∑ i, coherentLeftGain law₀ ((RH) t i) ((RU) t i)) ≤
        2 * deficit P (D G.dg) := by
      unfold deficit
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [h.atD t i]
      exact (hcell t i).2.1
    linarith only [h.third, hleft, hz, hg]
  · linarith only [h.destination, hg]
  · intro t i
    exact (h.atL t i).trans_le (link_bound H G g c hn hp _ _)
  · intro t i
    exact (h.atD t i).trans_le (hcell t i).1
  · intro t i
    rw [h.atD t i]
    exact prediction_information hd hn (hs (.H t i)) (hs (.U t i))
      (hs' _) (hs' _) (hsb _) (hsb _) (h.data t i).1 (h.data t i).2

end Networks.Exact
#print axioms Networks.Exact.physical_accounts
