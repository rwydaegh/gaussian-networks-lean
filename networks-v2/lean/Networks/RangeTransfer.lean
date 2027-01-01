import Networks.RangeBits
import Networks.RangeContacts

/-! The range theorem reduced to nominal, operational, and relay inputs. -/

noncomputable section

namespace Networks.Range

open Filter

variable {k : ℕ}

/-- The fixed physical core must implement the price argument at every
sufficiently large level. The implication is needed only for a positive,
sufficiently small vector supporting the prescribed point. -/
structure NominalData (H₀ : ScalarIC (Fin k)) (T C₀ K : ℝ) where
  L : ℕ
  Lpos : 0 < L
  a : ℝ
  apos : 0 < a
  B : ℝ
  threshold : ℝ
  threshold_pos : 0 < threshold
  vertical : ℕ → ℕ → Vertical
  horizontal : GridIndex → Fin 8 → ℝ
  nominal : ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    (vertical h j).Nominal L h a B C₀
  prices : ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h →
    ∀ i, |horizontal q i - gridMu h * (gridIndexPoint q i / 16)| ≤ (gridMu h)^8
  effective : ∀ A : Exact.Calibration k T C₀ K,
    SegmentUpperApprox
      ((Vertical.coreCurve L Lpos a B C₀ apos vertical nominal).trial A).rate
  operational : ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h → 0 < gridNumerator q →
    let v := vertical h (gridNumerator q)
    let p := horizontal q
    let s := fixedPrice v.P v.Q (v.rank L h (programTop q))
    0 < s → (∀ i, 0 < p i) → (∑ i, p i) + s < threshold →
    (∀ x ∈ programBody,
       gridFunctional (fun i => p i / s) x ≤
       gridFunctional (fun i => p i / s) (gridSegmentPoint q (programTop q))) →
    CoreAt H₀ T K (v.rate L h (programTop q))

/-- The same positive support is required at arbitrarily small signal
scales. The power and price constants may depend on the chosen scale. -/
def NominalFamily (H₀ : ScalarIC (Fin k)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T C₀ K : ℝ,
    0 < T ∧ T < δ ∧ T < 1 / (40 * (k : ℝ)) ∧
    0 ≤ C₀ ∧ C₀ ≤ 3 * (k : ℝ) * T / 4 ∧ 0 ≤ K ∧
    Nonempty (NominalData H₀ T C₀ K)

theorem NominalFamily.toCoreFamily {H₀ : ScalarIC (Fin k)} (hf : NominalFamily H₀) :
    CoreFamily H₀ := by
  intro δ hδ
  obtain ⟨T,C₀,K,hT,hδ',ht,hc,hc',hK,⟨d⟩⟩ := hf δ hδ
  refine ⟨T,C₀,K,Vertical.coreCurve d.L d.Lpos d.a d.B C₀ d.apos d.vertical d.nominal,
    hT,hδ',ht,hc,hc',hK,d.effective,?_⟩
  have htend : Tendsto (fun h => 18 * gridMu h) atTop (nhds 0) := by
    simpa using Vertical.gridMu_zero.const_mul 18
  filter_upwards [d.nominal,d.prices,d.operational,
    nominal_direction (B := d.B) (C₀ := C₀) d.apos d.Lpos,
    htend.eventually (gt_mem_nhds d.threshold_pos)] with h hn hp ho hd hs
  intro q hq hj _
  have hnum : gridNumerator q < 2 ^ (8 * h) := by
    rw [← hq]
    exact (gridDigitsEquiv q.1.1 q.2 q.1.2).isLt
  obtain ⟨hs',hp',hsmall,hsup⟩ := hd q hq _ (hn _ hnum) _ (hp q hq)
  exact ho q hq hj hs' hp' (hsmall.trans_lt hs) hsup

/-- Conditional fixed-topology realization in nats (u = 1) and bits
(u = log 2). The same edge mask works in both units and for every target. -/
theorem nominal_range (hk : 0 < k) {H₀ : ScalarIC (Fin k)} (hf : NominalFamily H₀)
    (hp : RelayInputs k) :
    ∃ w : Wiring (ExactNode k), ∀ u : ℝ, u = 1 ∨ u = Real.log 2 →
      ∀ A : ℝ, 0 ≤ A → LeftCE A →
        ∃ H : RelayChannel (ExactNode k), (w.atRate A).Fits H ∧
          H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A := by
  refine ⟨exactWiring H₀,?_⟩
  rintro u (rfl | rfl) A hA hl
  · simpa only [div_one] using exact_range hk hf.toCoreFamily hp A hA hl
  · exact exact_range_bits hk hf.toCoreFamily hp A hA hl

end Networks.Range

