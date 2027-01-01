import Networks.RangePlan
import Networks.RangeGridQR
import Networks.RangeSearch

/-! Computable dyadic contacts for the full family of grid sites. -/

noncomputable section

namespace Networks.Range

open Filter

variable {L : ℕ} {r T ρ : ℚ}

/-- Each horizontal and vertical contact has computable gain coordinates. -/
structure Plan.ComputableGains (d : Plan L r T ρ) : Prop where
  hor : ∀ i, CContact (fun p => d.x p i)
  vert : CContact d.y

/-- Select all nine contacts by uniform search at each clamped grid site. -/
theorem Plan.search (hL : 0 < L) (hr : 0 < r) (ht : 0 < T) (hρ : 0 < ρ) :
    ∃ d : Plan L r T ρ, d.ComputableGains := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨N₀, hContacts⟩ := eventually_atTop.1 (Contact.nine_contacts hL hr' ht' hρ' 0)
  let N := max 16 N₀
  have h16 : 16 ≤ N := le_max_left _ _
  let Q := selectIndex N h16
  have hGood (p : ℕ × ℕ) : ∃ x y, JointGood L r T ρ (Q p) x y := by
    have hLevel : N₀ ≤ (Q p).1.1 := (le_max_right 16 N₀).trans (le_max_left N p.1)
    obtain ⟨x, y, hx, hy, _⟩ := hContacts _ hLevel (Q p) rfl
    exact ⟨x, y, hx, hy⟩
  have hMu : QR (fun p => gridMu (Q p).1.1) := selectIndex_mu_qr N h16
  have hε := hMu.pow 8
  have hHoriz (i : Fin 8) : ∃ c : (ℕ × ℕ) → Contact, CContact c ∧ ∀ p,
      (c p).Good r T ρ (Contact.horizontalRank L (Q p) i)
        (gridMu (Q p).1.1 * (gridIndexPoint (Q p) i / 16)) ((gridMu (Q p).1.1) ^ 8) := by
    have hS : QR (fun p => gridMu (Q p).1.1 * (gridIndexPoint (Q p) i / 16)) := by
      simpa only [Rat.cast_ofNat] using hMu.mul ((selectIndex_point_qr N h16 i).div (QR.const 16))
    refine Contact.uniform_search ρ hr ht (Contact.horizontalRank_qr N h16 L i) hS hε
      (fun p => rank_interval hL (gridPoint_mem_Icc _ _ (Q p).2 i)) ?_
    intro p
    obtain ⟨x, y, hxy⟩ := hGood p
    exact ⟨x i, hxy.1 i⟩
  choose x hx hxGood using hHoriz
  have hVert (p : ℕ × ℕ) : ∃ y : Contact, (y.Good r T ρ (Contact.verticalRank L (Q p))
      (gridMu (Q p).1.1) ((gridMu (Q p).1.1) ^ 8)) := by
    obtain ⟨x, y, hxy⟩ := hGood p
    exact ⟨y, hxy.2⟩
  obtain ⟨y, hy, hyGood⟩ := Contact.uniform_search ρ hr ht (Contact.verticalRank_qr N h16 L)
    hMu hε (fun p => rank_interval hL (Contact.base_height (Q p))) hVert
  exact ⟨⟨N, h16, fun p i => x i p, y, fun p => ⟨fun i => hxGood i p, hyGood p⟩⟩, hx, hy⟩

end Networks.Range

#print axioms Networks.Range.Plan.search
