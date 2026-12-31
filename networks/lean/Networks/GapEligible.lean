import Networks.GapEncoding

/-! The built networks have a fixed number of relay stages and use only
nonnegative dyadic gains. -/

noncomputable section

namespace Networks.GapCore

open Capacity

/-- Absent links carry gain zero. Every present link is a positive dyadic. -/
def DyadicGain (q : ℚ) : Prop := q = 0 ∨ Exact.PosDyadic q

private theorem dyadic_mul {q r : ℚ} (hq : Exact.PosDyadic q) (hr : Exact.PosDyadic r) :
    Exact.PosDyadic (q * r) := by
  obtain ⟨hq0,a,b,hab⟩ := hq
  obtain ⟨hr0,c,d,hcd⟩ := hr
  refine ⟨mul_pos hq0 hr0, a*c,b+d,?_⟩
  rw [hab,hcd,Nat.cast_mul,pow_add,div_mul_div_comm]

private theorem dyadic_half {q : ℚ} (hq : Exact.PosDyadic q) : Exact.PosDyadic (q / 2) := by
  rw [div_eq_mul_inv]
  exact dyadic_mul hq ⟨by norm_num,1,1,by norm_num⟩

/-- Fixed physical parameters for the paired core, each a positive dyadic. -/
def DyadicLinks (l : Links) : Prop := Exact.PosDyadic l.noise ∧ Exact.PosDyadic l.weak ∧
  Exact.PosDyadic l.edge ∧ Exact.PosDyadic l.a ∧ Exact.PosDyadic l.b

private theorem dyadic_indicator (p : Prop) [Decidable p] {q : ℚ} (hq : DyadicGain q) :
    DyadicGain (if p then q else 0) := by
  split
  · exact hq
  · exact Or.inl rfl

theorem gain_dyadic {J T : Type} [DecidableEq J] [DecidableEq T] (E : EdgeSet J T)
    {l : Links} (hl : DyadicLinks l) (i j : Users J T) : DyadicGain (gain E l i j) := by
  rcases i with ⟨i, _ | _⟩ <;> rcases j with ⟨j, _ | _⟩
  · simp only [gain]
    split
    · exact Or.inr hl.2.2.2.1
    · exact dyadic_indicator _ (Or.inr (dyadic_mul (dyadic_mul hl.2.1 hl.2.2.1) hl.2.2.2.1))
  · exact dyadic_indicator _ (Or.inr (dyadic_mul hl.2.1 hl.2.2.2.2))
  · exact dyadic_indicator _ (Or.inr (dyadic_mul hl.1 hl.2.2.2.1))
  · exact dyadic_indicator _ (Or.inr (dyadic_mul hl.1 hl.2.2.2.2))

/-- Relay levels at most four give at most six edges on any source-to-sink
path. This is the unpadded direct topology. -/
def Eligible {ι : Type} [Fintype ι] (H : RelayChannel ι) : Prop :=
  (∀ v, H.level v ≤ 4) ∧ (∀ v, DyadicGain (H.source v)) ∧
    (∀ v, DyadicGain (H.sink v)) ∧ ∀ v u, DyadicGain (H.gain v u)

private theorem endpoint_dyadic (k : ℕ) : Exact.PosDyadic (Gap.endpointGain k) := by
  refine ⟨by unfold Gap.endpointGain; positivity, 2 ^ ((k + 1) / 2), 0, ?_⟩
  simp [Gap.endpointGain]

theorem direct_eligible {ι : Type} [Fintype ι] [DecidableEq ι] (C : ScalarIC ι) {h : ι → ℚ}
    (hh : ∀ i, Exact.PosDyadic (h i)) (hC : ∀ i j, DyadicGain (C.gain i j)) :
    Eligible (Gap.channel C h) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    cases v <;> simp [Gap.channel, Gap.level]
  · intro v
    cases v <;> first | exact Or.inl rfl | exact Or.inr (endpoint_dyadic _)
  · intro v
    cases v <;> first | exact Or.inl rfl | exact Or.inr (endpoint_dyadic _)
  · intro v u
    change DyadicGain (Gap.gain C h v u)
    cases v <;> cases u
    case P.R i j => exact dyadic_indicator _ (Or.inr (hh i))
    case E.P i j => exact dyadic_indicator _ (Or.inr (hh i))
    case H.P i j => exact dyadic_indicator _ (Or.inr (hh i))
    case U.E i j => exact hC i j
    case D.H i j => exact dyadic_indicator _ (Or.inr (dyadic_half (hh i)))
    case D.U i j => exact dyadic_indicator _ (Or.inr (dyadic_half (hh i)))
    all_goals exact Or.inl rfl

/-- The obstruction holds on the explicitly serialized, bounded-depth,
nonnegative dyadic direct networks above a supplied size threshold. The
family must use graphs large enough to meet that threshold. -/
theorem no_direct_linear_eligible_tables {slots : ℕ} (hslots : 1 < slots)
    {count : ℕ → ℕ} (hc : Computable count) (hcPos : ∀ e, 0 < count e)
    {E : (e : ℕ) → EdgeSet (Fin (count e)) (Fin slots)} (U : UniformCore count E)
    (hl : DyadicLinks U.links) (lower : ℕ)
    (hlarge : ∀ e, lower ≤ directRelayCount slots (count e) + 2)
    (haccess : ∀ h : Bool → ℚ, (∀ b, Exact.PosDyadic (h b) ∧ h b < 1) →
      Nonempty (DirectAccess count E U.links h)) :
    ∃ a : ℚ, 0 < a ∧ ¬ ∃ estimate : DirectData →. QCode, Partrec estimate ∧
      ∀ d, Eligible (decode slots d) → lower ≤ directRelayCount slots d.1 + 2 →
        ∃ q ∈ estimate d, |(q.val : ℝ) - (decode slots d).averageCapacity / Real.log 2| ≤
          (a : ℝ) * (directRelayCount slots d.1 + 2 : ℕ) := by
  have he (h : Bool → ℚ) (hh : ∀ b, Exact.PosDyadic (h b) ∧ h b < 1) :
      Nonempty (DirectEncoding count E U.links h DirectData (fun d => directRelayCount slots d.1 + 2)
        (fun d => (decode slots d).averageCapacity)
        (fun d => Eligible (decode slots d) ∧ lower ≤ directRelayCount slots d.1 + 2)) := by
    obtain ⟨A⟩ := haccess h hh
    refine ⟨⟨encode A, encode_computable A hc, ?_, fun _ => rfl,
      fun e => congrArg RelayChannel.averageCapacity (decode_encode A e)⟩⟩
    intro e
    refine ⟨?_,hlarge e⟩
    rw [decode_encode A]
    exact direct_eligible (channel (E e) U.links) (fun i => (hh i.2).1) (gain_dyadic (E e) hl)
  simpa only [and_imp] using no_direct_linear hslots hc hcPos U he

end Networks.GapCore

#print axioms Networks.GapCore.no_direct_linear_eligible_tables
