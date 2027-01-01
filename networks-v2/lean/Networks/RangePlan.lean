import Networks.RangeActive
import Networks.RangeGridQR

/-! A choice of horizontal and vertical contacts at each pair of integers. -/
noncomputable section

namespace Networks.Range
open Filter Set

/-- At every valid input the coordinates depend only on the integer pair.
The height enters later through the rate functional. -/
structure Plan (L : ℕ) (r T ρ : ℝ) where
  N : ℕ
  hN : 16 ≤ N
  x : (ℕ × ℕ) → Fin 8 → Contact
  y : (ℕ × ℕ) → Contact
  good : ∀ p, JointGood L r T ρ (selectIndex N hN p) (x p) (y p)

namespace Plan
variable {L n k : ℕ} {r T ρ : ℝ} (d : Plan L r T ρ)

def v (old : ℝ) (h j : ℕ) : Vertical :=
  Contact.assembled L (selectIndex d.N d.hN (h,j)) r old (d.x (h,j)) (d.y (h,j))

def p (q : GridIndex) (i : Fin 8) : ℝ :=
  (d.x (q.1.1,gridNumerator q) i).price r (Contact.horizontalRank L q i)

theorem at_site (q : GridIndex) (hq : d.N ≤ q.1.1) :
    JointGood L r T ρ q (d.x (q.1.1,gridNumerator q)) (d.y (q.1.1,gridNumerator q)) := by
  have hh := d.good (q.1.1,gridNumerator q)
  rw [selectIndex_gridNumerator d.N d.hN q hq] at hh
  exact hh

theorem nominal (hL : 0 < L) (hr : 0 < r) (old : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, j < 2 ^ (8 * h) →
    (d.v old h j).Nominal L h (Contact.margin L) (9 * L)
      (old + 9 * L * (Real.log (1+T)/2)) := by
  filter_upwards [eventually_ge_atTop d.N] with h hh
  intro j _
  have hn := (d.good (h,j)).nominal hL hr old
  rw [selectIndex_level,show max d.N (h,j).1 = h from max_eq_right hh] at hn
  exact hn

theorem prices :
    ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h →
      ∀ i, |d.p q i - gridMu h * (gridIndexPoint q i / 16)| ≤ (gridMu h)^8 := by
  filter_upwards [eventually_ge_atTop d.N] with h hh
  rintro q rfl i
  exact ((d.at_site q hh).1 i).2.2.2.2.2.le

def curve (hL : 0 < L) (hr : 0 < r) (old : ℝ) :
    CoreCurve (old + 9 * L * (Real.log (1+T)/2)) :=
  Vertical.coreCurve L hL (Contact.margin L) (9 * L) _ (by unfold Contact.margin; positivity)
    (d.v old) (d.nominal hL hr old)

end Plan

variable {L n k : ℕ} {r T ρ η K : ℝ} {H₀ : ScalarIC (Fin k)}

def Window (L : ℕ) (ρ : ℝ) := ρ * Contact.margin L / 2

def InWindow (L : ℕ) (ρ : ℚ) : ℚ := ρ * (1 / (6 * L)) / 2

@[simp] theorem inWindow_cast (L : ℕ) (ρ : ℚ) :
    (InWindow L ρ : ℝ) = Window L ρ := by
  simp [InWindow,Window,Contact.margin]

theorem PricedAt.operational (h : PricedAt H₀ L n r T ρ K η)
    (hL : 0 < L) (ht : 0 < T) (hρ : 0 < ρ)
    (o : Contact) (ho : o.Active r T ρ (1/L)) (hs : 0 < o.price r (1/L))
    (hs' : o.price r (1/L) < η) {a : ℝ} (d : Plan L r T a) (ha : a = Window L ρ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ h : ℕ in atTop, ∀ q : GridIndex, q.1.1 = h → 0 < gridNumerator q →
      let v := d.v (oldRate L n r o) h (gridNumerator q)
      let s := fixedPrice v.P v.Q (v.rank L h (programTop q))
      0 < s → (∀ i, 0 < d.p q i) → (∑ i, d.p q i) + s < θ →
      (∀ b ∈ programBody,
        gridFunctional (fun i => d.p q i / s) b ≤
        gridFunctional (fun i => d.p q i / s) (gridSegmentPoint q (programTop q))) →
      CoreAt H₀ T K (v.rate L h (programTop q)) := by
  subst a
  obtain ⟨θ,hθ,himpl⟩ := h o ho hs hs'
  have htend : Tendsto (fun h => T * (gridMu h)^5) atTop (nhds 0) := by
    simpa using (Vertical.gridMu_zero.pow 5).const_mul T
  have he : 0 < ρ * Contact.margin L / 2 := by unfold Contact.margin; positivity
  refine ⟨θ,hθ,?_⟩
  filter_upwards [eventually_ge_atTop d.N,htend.eventually (gt_mem_nhds he)] with h hh hsmall
  rintro q rfl _
  have hgood := d.at_site q hh
  obtain ⟨hx,hy⟩ := JointGood.active hgood hL ht hρ hsmall
  have hres := himpl q _ _ hx hy
  simp only [Plan.v, selectIndex_gridNumerator d.N d.hN q hh]
  rw [← assembled_rate] at hres
  simp only [Contact.price,topRank_eq] at hres
  exact hres

end Networks.Range

