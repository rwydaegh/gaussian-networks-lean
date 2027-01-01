import Networks.RangePriced
import Networks.LupinParameters

/-!
The four natural numbers at a range contact specify both physical power roots.
The rank price uses doubled nats, whereas the contact rate uses ordinary nats.
-/

noncomputable section

namespace Networks.Price

open CoreScore Lupin Range

/-- Convert an active contact at any fixed rank, retaining its two dyadic
roots and both of its numerical tests. -/
theorem contact_power (l : Links) {c : Contact} {r T ρ w : ℝ}
    (hr : r = physicalR l) (hT : 0 < T) (hT1 : T ≤ 1 / 100)
    (hρ : ρ ≤ physicalT l ^ 2 * T) (hc : c.Active r T ρ w) :
    ∃ p : DraftPower, Exact.PosDyadic p.first ∧ Exact.PosDyadic p.second ∧
      DraftPriceWindow l p w T ∧
      phi (draftFirstSNR p w) - phi (draftSecondSNR l p w) = c.price r w ∧
      draftRankRate l p w / 2 = c.rate r w := by
  subst r
  obtain ⟨hb, hd, hu, hv⟩ := hc
  let a := (c.m : ℚ) / 2 ^ c.n
  let b := (c.k : ℚ) / 2 ^ c.l
  have ha : (a : ℝ) = c.b := by simp [a, Contact.b]
  have hb' : (b : ℝ) = c.d := by simp [b, Contact.d]
  have ha₀ : 0 < a := by
    rw [← ha] at hb
    exact_mod_cast hb
  have hb₀ : 0 < b := by
    rw [← hb'] at hd
    exact_mod_cast hd
  let p : DraftPower := ⟨a, b, ha₀, hb₀⟩
  have hfirst : draftFirstSNR p w = c.b ^ 2 / w := by
    simp only [draftFirstSNR, p, ha]
  have hsecond : draftSecondSNR l p w = physicalR l * c.d ^ 2 / (1 - w) := by
    simp only [draftSecondSNR, draftPowerB, p, hb']
  refine ⟨p, ⟨ha₀, c.m, c.n, rfl⟩, ⟨hb₀, c.k, c.l, rfl⟩,
    ⟨hT, hT1, ?_, ?_⟩, ?_, ?_⟩
  · rw [hfirst]
    exact hu.le.trans hρ
  · rw [hsecond]
    exact hv.le.trans hρ
  · rw [hfirst, hsecond]
    rfl
  · rw [draftRankRate, hfirst, hsecond]
    rfl

theorem horizontalRank_bounds {L : ℕ} (hL : 0 < L) (q : GridIndex) (i : Fin 8) :
    0 < Contact.horizontalRank L q i ∧ Contact.horizontalRank L q i < 1 := by
  have hℓ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hx : gridIndexPoint q i ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) :=
    gridPoint_mem_Icc _ _ q.2 i
  exact ⟨div_pos (by linarith [hx.1]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hx.2])⟩

theorem topRank_bounds {L : ℕ} (hL : 0 < L) (q : GridIndex) :
    0 < topRank L q ∧ topRank L q < 1 := by
  have hℓ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hz : programTop q ∈ Set.Icc (0 : ℝ) 1 := height_mem_Icc _ _
  have hbase := Contact.base_height q
  have hμ : gridMu q.1.1 ≤ 1 := by
    simpa [gridMu] using gridMu_antitone (Nat.zero_le q.1.1)
  have he : gridEpsilon q.1.1 ≤ 1 := pow_le_one₀ (gridMu_pos _).le hμ
  have hv : gridEpsilon q.1.1 * programTop q ≤ 1 :=
    (mul_le_of_le_one_right (gridEpsilon_pos _).le hz.2).trans he
  have hv₀ := mul_nonneg (gridEpsilon_pos q.1.1).le hz.1
  have htop : (gridSegmentPoint q (programTop q)).2 =
      (gridSegmentPoint q 0).2 + gridEpsilon q.1.1 * programTop q := by
    simp [gridSegmentPoint]
  rw [topRank, htop]
  exact ⟨div_pos (by linarith [hbase.1]) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith [hbase.2])⟩

end Networks.Price
