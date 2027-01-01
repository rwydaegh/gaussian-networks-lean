import Networks.AWGN
import Networks.Clipping
import Networks.Parity

/-!
Choose two AWGN books strictly inside their link capacities and total power
budget. The rotation and clipping theorem enforces each scalar root's word
constraint, with vanishing additional error at large block lengths.
-/

noncomputable section

namespace Networks.Parity

open MeasureTheory ProbabilityTheory Letters Letters.Channel

private theorem backedOffPower {p gain rate : ℝ} (hp : 0 < p) (hg : 0 < gain)
    (hr : rate < Real.log (1 + gain ^ 2 * p) / 2) :
    ∃ q, 0 < q ∧ q < p ∧ rate < Real.log (1 + gain ^ 2 * q) / 2 := by
  let low := (Real.exp (2 * rate) - 1) / gain ^ 2
  have hg₂ : 0 < gain ^ 2 := pow_pos hg 2
  have hExp : Real.exp (2 * rate) < 1 + gain ^ 2 * p := by
    simpa [Real.exp_log (by positivity : 0 < 1 + gain ^ 2 * p)] using
      (Real.exp_lt_exp.mpr (show 2 * rate < Real.log (1 + gain ^ 2 * p) by linarith))
  have hlo : low < p := (div_lt_iff₀ hg₂).mpr (by linarith)
  obtain ⟨q, hlow, hqp⟩ := exists_between (max_lt hp hlo)
  have hq : 0 < q := (le_max_left _ _).trans_lt hlow
  have hlt : Real.exp (2 * rate) < 1 + gain ^ 2 * q := by
    have := (div_lt_iff₀ hg₂).mp ((le_max_right 0 low).trans_lt hlow)
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp] at hlog
  exact ⟨q, hq, hqp, by linarith⟩

/-- Two scalar roots with separate peak constraints carry the J and Z
indices simultaneously at any rates strictly below their respective
power allocations. The label maps may have any joint distribution under
the uniform source message. -/
theorem pair_books {k : ℕ} {p j₀ z δ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hj : j₀ < j k p) (hz : z < f p) (he : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, 0 < n → N ≤ n →
      ∀ {M A B : Type} [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]
        [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
        (a : M → A) (b : M → B),
        Real.log (Fintype.card A : ℝ) / n ≤ j₀ → Real.log (Fintype.card B : ℝ) / n ≤ z →
        ∃ (X Y : M → Space n) (dj : Space n → A) (dz : Space n → B),
          (∀ x, ‖X x‖ ^ 2 ≤ (n : ℝ)) ∧ (∀ x, ‖Y x‖ ^ 2 ≤ (n : ℝ)) ∧
          Measurable dj ∧ Measurable dz ∧
          (((Fano.uniform M).prod (stdGaussian (Space n))).real
            {w | dj (g k • halfSum (X w.1) (Y w.1) + w.2) ≠ a w.1} ≤ δ) ∧
          (((Fano.uniform M).prod (stdGaussian (Space n))).real
            {w | dz (h • halfDiff (X w.1) (Y w.1) + w.2) ≠ b w.1} ≤ δ) := by
  obtain ⟨p₀, hp₀, hpp, hj₁⟩ := backedOffPower hp (g_pos k) (show
    j₀ < Real.log (1 + g k ^ 2 * p) / 2 from hj)
  obtain ⟨q₀, hq₀, hq, hz₁⟩ := backedOffPower (sub_pos.mpr hp1) (show 0 < h by norm_num [h])
    (show z < Real.log (1 + h ^ 2 * (1 - p)) / 2 from hz)
  have hpq : p₀ + q₀ < 1 := by linarith
  have he' : 0 < δ / 2 := half_pos he
  obtain ⟨Nj, hNj⟩ := awgn_books hp₀ hj₁ he'
  obtain ⟨Nz, hNz⟩ := awgn_books hq₀ hz₁ he'
  let β := 4 * p₀ * q₀ / (1 - p₀ - q₀) ^ 2
  obtain ⟨Nt, hNt⟩ := exists_nat_gt (β / (δ / 2))
  refine ⟨max Nj (max Nz Nt), ?_⟩
  intro n hn hN M A B _ _ _ _ _ _ _ _ _ _ _ _ a b ha hb
  obtain ⟨x, dj, hx, hdj, hej⟩ := hNj n hn (by omega) a ha
  obtain ⟨y, dz, hy, hdz, hez⟩ := hNz n hn (by omega) b hb
  have hmargin : δ / 2 + 4 * p₀ * q₀ / ((n : ℝ) * (1 - p₀ - q₀) ^ 2) ≤ δ := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have ht : β / (δ / 2) < (n : ℝ) := hNt.trans_le (by exact_mod_cast (show Nt ≤ n by omega))
    have ht' : β / (n : ℝ) < δ / 2 := by
      exact (div_lt_iff₀ hn').mpr (by simpa [mul_comm] using (div_lt_iff₀ he').mp ht)
    rw [mul_comm (n : ℝ), ← div_div]
    change δ / 2 + β / (n : ℝ) ≤ δ
    linarith
  exact scalar_root_books a b x y dj dz hn hpq hx hy hdj hdz hej hez hmargin

end Networks.Parity
