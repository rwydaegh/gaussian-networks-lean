import Networks.RangeCore
import Networks.RangeMask
import Networks.Exact

/-!
# Reduction to the operational core and one-packet relay inputs

There is no capacity equality among the hypotheses. A single core support
is fixed before choosing the target, the signal scale and the program.
-/

noncomputable section

namespace Networks.Range

open Filter

variable {k : ℕ} {T C₀ K : ℝ}

def branchGain (h j : ℕ) : ℚ := (j : ℚ) / 2 ^ (7 * h)

theorem branchGain_pos {h j : ℕ} (hj : 0 < j) : Exact.PosDyadic (branchGain h j) :=
  ⟨by unfold branchGain; positivity, j, 7 * h, rfl⟩

theorem branchGain_rate (h j : ℕ) : Exact.D (branchGain h j) = branchRate h j := by
  simp [Exact.D, branchGain, branchRate, div_eq_mul_inv]

/-- At the selected top the rank and heat estimates must supply a scalar
interference channel, its rate vector and the price for dependent inputs. -/
def CoreAt (H₀ : ScalarIC (Fin k)) (T K C : ℝ) : Prop :=
  ∃ (H : ScalarIC (Fin k)) (r : Fin k → ℝ),
    (∀ i j, H₀.gain i j = 0 ↔ H.gain i j = 0) ∧
    (∀ i j, H.gain i j ≠ 0 → Exact.PosDyadic (H.gain i j)) ∧
    (∀ i, H.power i = 1) ∧ r ∈ H.region ∧
    (∀ i, 0 < r i ∧ r i < 3 * T / 4) ∧
    (∑ i, r i) = C ∧ H.DependencePrice (∑ i, r i) K

/-- This is the remaining core construction. The price K may depend on T.
Only values at supported tops have to be physically realized. The numerical
trial function can be extended outside the valid input range by constants. -/
def CoreFamily (H₀ : ScalarIC (Fin k)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (T C₀ K : ℝ) (c : CoreCurve C₀),
    0 < T ∧ T < δ ∧ T < 1 / (40 * (k : ℝ)) ∧
    0 ≤ C₀ ∧ C₀ ≤ 3 * (k : ℝ) * T / 4 ∧ 0 ≤ K ∧
    (∀ A : Exact.Calibration k T C₀ K, SegmentUpperApprox (c.trial A).rate) ∧
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h → 0 < gridNumerator q →
      SupportedTop q → CoreAt H₀ T K (c.C h (gridNumerator q) (programTop q))

/-- Uniform version of the two residual inputs to the positive relay transfer.
These are statements about local coding witnesses and arbitrary-code cuts. -/
def RelayInputs (k : ℕ) : Prop :=
  ∀ {T C₀ K : ℝ} (A : Exact.Calibration k T C₀ K) (H : ScalarIC (Fin k))
    (r : Fin k → ℝ) (g : ℚ), T < 1 / (40 * (k : ℝ)) → Exact.PosDyadic g →
    (∀ i j, H.gain i j ≠ 0 → Exact.PosDyadic (H.gain i j)) →
    (∀ i, H.power i = 1) → r ∈ H.region → (∀ i, 0 < r i ∧ r i < 3 * T / 4) →
    |(∑ i, r i) - C₀| < A.radius → H.DependencePrice (∑ i, r i) K →
    Exact.ReceiverProofs A H r g

private theorem index_exists {h j : ℕ} (hh : 16 ≤ h) (hj : j < 2 ^ (8 * h)) :
    ∃ q : GridIndex, q.1.1 = h ∧ gridNumerator q = j :=
  ⟨⟨⟨h, (gridDigitsEquiv h hh).symm ⟨j,hj⟩⟩,hh⟩,rfl,
    congrArg Fin.val ((gridDigitsEquiv h hh).apply_symm_apply ⟨j,hj⟩)⟩

theorem calibrated_grid (hk : 0 < k) {H₀ : ScalarIC (Fin k)} (hc : CoreFamily H₀)
    (hp : RelayInputs k) : (exactWiring H₀).RealizesGrid height := by
  intro ε hε
  have hscale : 0 < 6 * (k : ℝ)^2 := by positivity
  obtain ⟨T,C₀,K,c,hT,ht,hts,hC₀,hs,hK,hu,hcore⟩ :=
    hc _ (div_pos hε hscale)
  obtain ⟨A⟩ := Exact.exists_calibration hk hT hts hC₀ hs hK
  have hsmall : A.U C₀ < ε := by
    have h0 : |C₀ - C₀| < A.radius := by simpa using A.radius_pos
    exact (A.U_size h0).2.trans ((lt_div_iff₀' hscale).mp ht)
  refine ⟨c.trial A,hsmall,c.regular A,hu A,?_⟩
  filter_upwards [hcore,c.near A.radius_pos,eventually_ge_atTop 16] with h hh hn h16
  intro j hj hj'
  obtain ⟨q,hq,hq'⟩ := index_exists h16 hj'
  have hat := hh q hq (by rw [hq']; exact hj) (supported_top q)
  unfold programTop at hat
  rw [hq',hq] at hat
  obtain ⟨H,r,hmask,hd,hpow,hr,hrT,he,hprice⟩ := hat
  have hnear : |(∑ i, r i) - C₀| < A.radius := by
    rw [he]
    exact hn j hj' _ (height_mem_Icc _ _)
  have hg : Exact.PosDyadic (branchGain h j) := branchGain_pos hj
  have hrec := hp A H r _ hts hg hd hpow hr hrT hnear hprice
  obtain ⟨G,hG,hm,hlo,hcon⟩ := Exact.physical_of_receivers A H r _ hts hrec
  obtain ⟨hcap,havg⟩ := Exact.capacity_eq A H G _ r hm hpow hr hrT hnear hprice hlo hcon
  refine ⟨_,exactWiring_fits H₀ H G hG hg hmask hd,?_⟩
  rw [hcap,havg,he,branchGain_rate,add_comm]
  exact ⟨rfl,rfl⟩

/-- Conditional fixed-topology range theorem. The graph has k copies of
the same k-user core. All nonzero gains are positive dyadics, and the zero
target uses the same graph with the sink cut disconnected. -/
theorem exact_range (hk : 0 < k) {H₀ : ScalarIC (Fin k)} (hc : CoreFamily H₀)
    (hp : RelayInputs k) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : RelayChannel (ExactNode k), ((exactWiring H₀).atRate A).Fits H ∧
      H.capacity = A ∧ H.averageCapacity = A ∧ H.maximalCapacity = A :=
  fixed_wiring_range (calibrated_grid hk hc hp) A ha hl

end Networks.Range

