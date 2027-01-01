import Networks.RangeDual

/-! Selection with the identity response. The program and its trial rate
refer only to the nominal data. Actual channels are used at supported tops. -/

noncomputable section

namespace Networks.Range

open Filter

variable {k : ℕ} {H₀ : ScalarIC (Fin k)} {T C₀ K : ℝ}

/-- The sum of the core rates enters the interference sum without amplification. -/
def CoreCurve.identityTrial (c : CoreCurve C₀) : Trial where
  core := c.C
  response := id
  center := C₀
  slope := 1
  deriv := hasDerivAt_id C₀
  slope_pos := zero_lt_one
  base := c.base
  top := c.top

theorem CoreCurve.regular_identity (c : CoreCurve C₀) : c.identityTrial.Regular := by
  unfold Trial.Regular
  filter_upwards [c.increasing] with h hi
  intro j _ hj
  obtain ⟨hc,hm⟩ := hi j hj
  exact ⟨continuousOn_const.add hc, fun x hx y hy hxy =>
    add_lt_add_right (hm hx hy hxy) _⟩

/-- All sufficiently late selected tops implement the same formula
that was used for the numerical test. -/
theorem NominalData.realizes_top (d : NominalData H₀ T C₀ K) :
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h → 0 < gridNumerator q →
      CoreAt H₀ T K ((d.vertical h (gridNumerator q)).rate d.L h (programTop q)) := by
  have htend : Tendsto (fun h => 18 * gridMu h) atTop (nhds 0) := by
    simpa using Vertical.gridMu_zero.const_mul 18
  filter_upwards [d.nominal,d.prices,d.operational,
    nominal_direction (B := d.B) (C₀ := C₀) d.apos d.Lpos,
    htend.eventually (gt_mem_nhds d.threshold_pos)] with h hn hp ho hd hs
  intro q hq hj
  have hnum : gridNumerator q < 2 ^ (8 * h) := by
    rw [← hq]
    exact (gridDigitsEquiv q.1.1 q.2 q.1.2).isLt
  obtain ⟨hs',hp',hsmall,hsup⟩ := hd q hq _ (hn _ hnum) _ (hp q hq)
  exact ho q hq hj hs' hp' (hsmall.trans_lt hs) hsup

/-- A fixed core size and mask suffice. The extra gain is positive and dyadic.
The selected core has simultaneous operational rates and a dependence bound. -/
theorem DualFamily.select_ic (hf : DualFamily H₀) {A : ℝ} (ha : 0 < A) (hl : LeftCE A) :
    ∃ (T K C : ℝ) (g : ℚ), Exact.PosDyadic g ∧ CoreAt H₀ T K C ∧ C + Exact.D g = A := by
  have hscale : 0 < (k : ℝ) + 1 := by positivity
  obtain ⟨T,C₀,K,hT,hδ,_,_,hC,_,⟨d⟩⟩ := hf _ (div_pos ha hscale)
  have hc : C₀ < A := by
    apply hC.trans_lt
    apply lt_of_le_of_lt _ ((lt_div_iff₀' hscale).mp hδ)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hT.le]
  let c := Vertical.coreCurve d.L d.Lpos d.a d.B C₀ d.apos d.vertical d.nominal
  obtain ⟨N,hN⟩ := eventually_atTop.1 d.toNominalData.realizes_top
  obtain ⟨q,hq,hj,_,he⟩ := c.identityTrial.supported_realization c.regular_identity
    d.identityEffective hl hc N
  refine ⟨T,K,_,branchGain q.1.1 (gridNumerator q),branchGain_pos hj,
    hN _ hq q rfl hj,?_⟩
  rw [branchGain_rate,add_comm]
  exact he

end Networks.Range
