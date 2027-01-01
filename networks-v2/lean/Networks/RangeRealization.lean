import Networks.RangeQueries
import Networks.RangeDual
import Networks.RangeGridEnum

/-!
# The numerical range from the fixed priced core

All nine contacts are found by uniform search at rational base ranks.
Their prices remain valid at the selected top, which is not an input
to the search. Both trial responses have uniform upper names.
-/

noncomputable section
namespace Networks.Range
open Filter

variable {k L n : ℕ} {r T ρ : ℚ} {K η : ℝ} {H₀ : ScalarIC (Fin k)}

theorem PricedAt.dualData (hp : PricedAt H₀ L n r T ρ K η)
    (hL : 2 ≤ L) (hr : 0 < (r : ℝ)) (ht : 0 < (T : ℝ)) (hρ : 0 < (ρ : ℝ))
    (hη : 0 < η) :
    ∃ o : Contact, 0 ≤ o.rate r (1/L) ∧ o.rate r (1/L) ≤ T ∧
      Nonempty (DualData H₀ T (centerRate L n r T o) K) := by
  obtain ⟨o,ho,hs,hs',hlo,hhi⟩ := choose_ordinary hL hr ht hρ hη
  have hl : 0 < L := by omega
  have hr' : 0 < r := by exact_mod_cast hr
  have ht' : 0 < T := by exact_mod_cast ht
  have hρ' : 0 < ρ := by exact_mod_cast hρ
  have hwin : 0 < InWindow L ρ := by unfold InWindow; positivity
  obtain ⟨d,hg⟩ := Plan.search hl hr' ht' hwin
  obtain ⟨θ,hθ,himpl⟩ := hp.operational hl ht hρ o ho hs hs' d (inWindow_cast L ρ)
  refine ⟨o,hlo,hhi,⟨{
    L := L
    Lpos := hl
    a := Contact.margin L
    apos := by unfold Contact.margin; positivity
    B := 9 * L
    threshold := θ
    threshold_pos := hθ
    vertical := d.v (oldRate L n r o)
    horizontal := d.p
    nominal := d.nominal hl hr _
    prices := d.prices
    effective := fun A => d.calibrated_upper hg hL hr' n o A
    operational := himpl
    identityEffective := d.identity_upper hg hL hr' n o
  }⟩⟩

theorem PricedGrid.dual (hp : PricedGrid H₀) : DualFamily H₀ := by
  obtain ⟨L,n,hL,hk,h⟩ := hp
  have hk' : 0 < k := by omega
  intro δ hδ
  obtain ⟨T,r,ρ,K,η,ht,hsmall,hr,hρ,hK,hη,hp⟩ :=
    h (min δ (1 / (40 * (k : ℝ)))) (lt_min hδ (by positivity))
  obtain ⟨o,hlo,hhi,hd⟩ := hp.dualData hL hr ht hρ hη
  obtain ⟨hcen,hcen'⟩ := center_bounds hk ht hlo hhi
  exact ⟨T,centerRate L n r T o,K,ht,(lt_min_iff.mp hsmall).1,
    (lt_min_iff.mp hsmall).2,hcen,hcen',hK,hd⟩

theorem PricedGrid.nominal (hp : PricedGrid H₀) : NominalFamily H₀ :=
  hp.dual.nominal

/-- The mask is chosen before the rate unit and the target. -/
theorem priced_range (hp : PricedGrid H₀) (hrelay : RelayInputs k) :
    ∃ w : Wiring (ExactNode k), ∀ u : ℝ, u = 1 ∨ u = Real.log 2 →
      ∀ A : ℝ, 0 ≤ A → LeftCE A →
        ∃ H : RelayChannel (ExactNode k), (w.atRate A).Fits H ∧
          H.capacity / u = A ∧ H.averageCapacity / u = A ∧ H.maximalCapacity / u = A := by
  have hk : 0 < k := by
    obtain ⟨L,n,hL,hk,_⟩ := hp
    omega
  exact nominal_range hk hp.nominal hrelay

end Networks.Range

#print axioms Networks.Range.PricedGrid.dual
#print axioms Networks.Range.priced_range

