import Networks.RangeActive

/-! Dyadic ordinary contacts and bounds on the center of the rate interval. -/

noncomputable section

namespace Networks.Range

/-- The ordinary rank is strictly between zero and one. -/
theorem ordinary_rank {L : ℕ} (hL : 2 ≤ L) :
    0 < (1 : ℝ) / L ∧ 1 / (L : ℝ) < 1 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < L := by linarith
  exact ⟨div_pos zero_lt_one hpos, (div_lt_iff₀ hpos).mpr (by linarith)⟩

/-- At the ordinary rank, choose an active dyadic contact of small positive price. -/
theorem choose_ordinary {L : ℕ} {r T ρ η : ℝ} (hL : 2 ≤ L) (hr : 0 < r)
    (ht : 0 < T) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ o : Contact, o.Active r T ρ (1 / L) ∧
      0 < o.price r (1 / L) ∧ o.price r (1 / L) < η ∧
      0 ≤ o.rate r (1 / L) ∧ o.rate r (1 / L) ≤ T := by
  let w : ℝ := 1 / L
  obtain ⟨hw, hw'⟩ := ordinary_rank hL
  let a := min w (1 - w)
  have ha : 0 < a := lt_min hw (sub_pos.mpr hw')
  have hlow : a ≤ w := min_le_left _ _
  have hhigh : w ≤ 1 - a := by
    have h : a ≤ 1 - w := min_le_right _ _
    linarith
  obtain ⟨η', hη', hchoose⟩ := nominal_exists_dyadic ha ht hρ
  let s := min η η' / 2
  have hs : 0 < s := div_pos (lt_min hη hη') (by norm_num)
  have hsη : 2 * s ≤ η := by unfold s; linarith [min_le_left η η']
  have hsη' : s ≤ η' := by unfold s; linarith [min_le_right η η']
  let t := Real.log (1 + T) / 2
  have htpos : 0 < t := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have htupper : 2 * t ≤ T := by
    unfold t
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + T by linarith)]
  let ε := min s t
  have hε : 0 < ε := lt_min hs htpos
  have hεs : ε ≤ s := min_le_left _ _
  have hεt : ε ≤ t := min_le_right _ _
  obtain ⟨m, j, k, l, hb, hd, hu, hv, hrate, hprice⟩ :=
    hchoose hlow hhigh hr hs.le hsη' hε
  let o : Contact := ⟨m, j, k, l⟩
  change |o.rate r w - t| < ε at hrate
  change |o.price r w - s| < ε at hprice
  obtain ⟨hrate₁, hrate₂⟩ := abs_lt.mp hrate
  obtain ⟨hprice₁, hprice₂⟩ := abs_lt.mp hprice
  exact ⟨o, ⟨hb, hd, hu, hv⟩, by linarith, by linarith, by linarith, by linarith⟩

/-- The center lies between zero and three quarters of `k * T`. -/
theorem center_bounds {k L n : ℕ} {r T : ℝ} (hk : k = 2 * (n + 9 * L))
    (ht : 0 < T) {o : Contact} (ho : 0 ≤ o.rate r (1 / L))
    (ho' : o.rate r (1 / L) ≤ T) :
    0 ≤ centerRate L n r T o ∧ centerRate L n r T o ≤ 3 * (k : ℝ) * T / 4 := by
  have hlog : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (1 + T) ≤ T := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + T by linarith)]
  unfold centerRate oldRate
  constructor
  · positivity
  · calc
      _ ≤ (n : ℝ) * T + 9 * L * (T / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left ho' (Nat.cast_nonneg n))
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog' (by norm_num))
            (by positivity))
      _ ≤ 3 * (k : ℝ) * T / 4 := by
        rw [hk]
        push_cast
        nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht.le,
          mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) ht.le]

end Networks.Range

#print axioms Networks.Range.ordinary_rank
#print axioms Networks.Range.choose_ordinary
#print axioms Networks.Range.center_bounds
