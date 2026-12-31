import Networks.ProjectedAWGN
import Networks.Maximal
import Networks.LocalBooks
import Networks.RelayTheorem

/-!
The scalar interference channel and the relay network use the same calibration.
The relay gains are fixed before the block length, error and rate slack.
-/

noncomputable section

namespace Networks.Combined

open CoreScore

variable {I J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
  (G : Layout I J T)

abbrev users (J T : Type) [Fintype J] [Fintype T] :=
  Fintype.card (Vertex J T × Bool)

/-- Joint conclusion in nats. The two relay capacities use the same gains
with per-word and expected power constraints respectively. -/
def FixedPair (s k m : ℕ) (u : ℝ) (a b : Split)
    (H : ScalarIC (Fin k)) (A : Parity.Gains m (Fin k)) (N : ℕ) : Prop :=
  let R := Parity.physical H A
  (∀ i, H.power i = 1) ∧
  H.sumCapacity = CoreScore.value s N u a b ∧
  ¬ IsComputableReal H.sumCapacity ∧
  R.capacity = Parity.value m k H.sumCapacity ∧
  R.averageCapacity = R.capacity ∧ R.maximalCapacity = R.capacity ∧
  ¬ IsComputableReal R.capacity ∧ ¬ IsComputableReal R.averageCapacity

theorem fixed_pair_of_calibration {u : ℝ} (hN : 1 < Fintype.card T)
    (hu : 0 < u) (hu1 : u < 1) (hnc : ¬ IsComputableReal u)
    (c : Calibrated G u)
    (hc : target u c.a c.b ∈ (channel G c.l c.a c.b).region)
    {m : ℕ} (hm : 2 ≤ m) (hk : users J T ≤ m) (hK : c.K ≤ (m : ℝ))
    (A : Parity.Gains m (Sender J T))
    (hl : Parity.LowerInput (channel G c.l c.a c.b) A (target u c.a c.b)) :
    FixedPair (Fintype.card J) (users J T) m u c.a c.b
      (channel G c.l c.a c.b) A (Fintype.card T) := by
  let H := channel G c.l c.a c.b
  let r : Sender J T → ℝ := target u c.a c.b
  have hp : ∀ i, H.power i = 1 := fun _ => rfl
  have hr : ∀ i, r i ≤ Parity.d := fun i => (target_bounds hN hu hu1 c.a c.b i).2.le
  have hsum : H.sumCapacity = ∑ i, r i := H.sumCapacity_eq_of_price hc c.price
  have hh := target_not_computable G hN hu hnc c
  obtain ⟨he,hav⟩ := Parity.relay_capacity H A r hp hc hr c.price hm hk hK hl
  obtain ⟨hn,han⟩ := Parity.relay_not_computable H A r hp hc hr c.price hm hk hK hl hh
  exact ⟨hp, hsum.trans (target_sum u c.a c.b), capacity_not_computable G hN hu hnc c hc,
    he.trans (congrArg (Parity.value m (users J T)) hsum.symm), hav.trans he.symm,
    (Parity.physical H A).maximalCapacity_eq_capacity, hn, han⟩

/-- The outstanding inputs are the anchor inequality and exact witnesses on
one fixed layout, and the finite-law comparison for that layout. -/
theorem fixed_pair {u K : ℝ} (hN : 1 < Fintype.card T)
    (hu : 0 < u) (hu1 : u < 1) (hnc : ¬ IsComputableReal u)
    (hK : 0 ≤ K) (hg : AnchorBound G u K) (ha : Approaches G u)
    (hw : ComparisonWindow G u) :
    ∃ (l : Links) (a b : Split) (m : ℕ) (A : Parity.Gains m (Sender J T)),
      FixedPair (Fintype.card J) (users J T) m u a b
        (channel G l a b) A (Fintype.card T) := by
  obtain ⟨c⟩ := exists_calibration G hN hu hu1 hK hg hw
  obtain ⟨n,hn⟩ := exists_nat_gt c.K
  let m := n + users J T + 2
  have hm : 2 ≤ m := by unfold m; omega
  have hk : users J T ≤ m := by unfold m; omega
  have hc : c.K ≤ (m : ℝ) := hn.le.trans (Nat.cast_le.mpr (by unfold m; omega))
  obtain ⟨A,hA⟩ := Parity.exists_lower_input (m := m) (channel G c.l c.a c.b) (target u c.a c.b)
  exact ⟨c.l,c.a,c.b,m,A,fixed_pair_of_calibration G hN hu hu1 hnc c
    (achievable_of_single G hN hu hu1 ha singleProjectionCoding c.l c.a c.b) hm hk hc A hA⟩

/-- No auxiliary coding or Gaussian inequality for the relay network is
assumed. Given an achievable core point and a price for dependence, there
is a single finite choice of rational wiring attaining the formula. -/
theorem transfer {k : ℕ} (H : ScalarIC (Fin k)) (r : Fin k → ℝ)
    {K : ℝ} (hunit : ∀ i, H.power i = 1) (hr : r ∈ H.region)
    (hcap : ∀ i, r i ≤ Parity.d) (hprice : H.DependencePrice (∑ i, r i) K) :
    ∃ (m : ℕ) (A : Parity.Gains m (Fin k)),
      let R := Parity.physical H A
      H.sumCapacity = ∑ i, r i ∧
      R.capacity = Parity.value m k H.sumCapacity ∧
      R.averageCapacity = R.capacity ∧
      (IsComputableReal R.capacity ↔ IsComputableReal H.sumCapacity) := by
  obtain ⟨n,hn⟩ := exists_nat_gt K
  let m := n + k + 2
  have hm : 2 ≤ m := by unfold m; omega
  have hk : k ≤ m := by unfold m; omega
  have hc : K ≤ (m : ℝ) := hn.le.trans (Nat.cast_le.mpr (by unfold m; omega))
  obtain ⟨A,hA⟩ := Parity.exists_lower_input (m := m) H r
  have hsum := H.sumCapacity_eq_of_price hr hprice
  obtain ⟨he,hav⟩ := Parity.relay_capacity H A r hunit hr hcap hprice hm hk hc hA
  exact ⟨m,A,hsum,he.trans (congrArg (Parity.value m k) hsum.symm), hav.trans he.symm,
    (Parity.relay_computable_iff H A r hunit hr hcap hprice hm hk hc hA).1⟩

end Networks.Combined

#print axioms Networks.Combined.transfer

#print axioms Networks.Combined.fixed_pair

