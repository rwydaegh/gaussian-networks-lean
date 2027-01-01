import Networks.RangeCuts
import Networks.RangeRelay

/-! Uniform rational upper approximations for clamped segment inputs. -/

namespace Networks.Range

open Capacity Filter

theorem qr_clamp_qcode {α : Type} [Primcodable α] {q : α → QCode} (hq : Computable q) :
    QR (fun p => max 0 (min 1 ((q p).val : ℝ))) := by
  simpa only [Rat.cast_zero, Rat.cast_one] using
    (QR.const (0 : ℚ)).max ((QR.const (1 : ℚ)).min (QR.code hq))

/-- Search for a rational between each input value and that value plus the stage error. -/
private theorem upperStreamOfEffective {α : Type} [Primcodable α] {f : α → ℝ}
    (hf : Effective f) :
    ∃ upper : α × ℕ → QCode, Computable upper ∧
      ∀ p : α, IsGLB (Set.range fun n => ((upper (p, n)).val : ℝ)) (f p) := by
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let R (p : α × ℕ) (q : QCode) : Prop :=
    f p.1 < (q.val : ℝ) ∧ (q.val : ℝ) - radius p.2 < f p.1
  have hstage : Computable (fun p : (α × ℕ) × QCode => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hradius : QR (fun p : (α × ℕ) × QCode => radius p.1.2) := by
    simpa only [radius, Rat.cast_one] using
      (QR.const (1 : ℚ)).div ((QR.natCast hstage).add (QR.const (1 : ℚ)))
  have hq : QR (fun p : (α × ℕ) × QCode => (p.2.val : ℝ)) := QR.code Computable.snd
  obtain ⟨shift, hshift, hval⟩ := hq.sub hradius
  have hinput : Computable (fun p : (α × ℕ) × QCode => p.1.1) :=
    Computable.fst.comp Computable.fst
  have habove : REPred (fun p : (α × ℕ) × QCode => f p.1.1 < (p.2.val : ℝ)) :=
    re_comp (P := fun p : α × QCode => f p.1 < (p.2.val : ℝ))
      (f := fun p : (α × ℕ) × QCode => (p.1.1, p.2)) hf.upper (hinput.pair Computable.snd)
  have hbelow : REPred (fun p : (α × ℕ) × QCode => ((shift p).val : ℝ) < f p.1.1) :=
    re_comp (P := fun p : α × QCode => (p.2.val : ℝ) < f p.1)
      (f := fun p : (α × ℕ) × QCode => (p.1.1, shift p)) hf.lower (hinput.pair hshift)
  have hR : REPred (fun p : (α × ℕ) × QCode => R p.1 p.2) :=
    (re_and habove hbelow).of_eq fun p => by simp only [R, hval]
  have htotal (p : α × ℕ) : ∃ q, R p q := by
    have hpos : 0 < radius p.2 := by dsimp [radius]; positivity
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right (f p.1) hpos)
    obtain ⟨c, hc⟩ := QCode.surjective_val q
    refine ⟨c, ?_⟩
    change f p.1 < (c.val : ℝ) ∧ (c.val : ℝ) - radius p.2 < f p.1
    rw [hc]
    exact ⟨hq₁, sub_lt_iff_lt_add.mpr hq₂⟩
  obtain ⟨upper, hupper, hspec⟩ := re_choice (R := R) hR htotal
  refine ⟨upper, hupper, fun p => ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact (hspec (p, n)).1.le
  · intro y hy
    by_contra! hxy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
    have hle : y ≤ ((upper (p, n)).val : ℝ) := hy (Set.mem_range_self n)
    have hclose : ((upper (p, n)).val : ℝ) - radius n < f p := (hspec (p, n)).2
    dsimp [radius] at hclose
    linarith

theorem uniform_upper_of_effective {f : ℕ → ℕ → ℝ → ℝ}
    (hf : Effective (fun p : ℕ × ℕ × QCode => f p.1 p.2.1 (p.2.2.val : ℝ))) :
    UniformUpperApprox f :=
  upperStreamOfEffective hf

theorem segment_upper_of_effective {f : ℕ → ℕ → ℝ → ℝ}
    (hf : ∀ᶠ n : ℕ in atTop, Effective (fun p : ℕ × ℕ × QCode =>
      f (max n p.1) (p.2.1 % 2 ^ (8 * max n p.1)) (max 0 (min 1 (p.2.2.val : ℝ))))) :
    SegmentUpperApprox f := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 hf
  let g (h j : ℕ) (z : ℝ) : ℝ :=
    f (max n h) (j % 2 ^ (8 * max n h)) (max 0 (min 1 z))
  have hagree (h : ℕ) (hh : n ≤ h) (j : ℕ) (hj : j < 2 ^ (8 * h))
      (q : ℚ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) : g h j q = f h j q := by
    have hq₀' : 0 ≤ (q : ℝ) := by exact_mod_cast hq₀
    have hq₁' : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
    simp [g, max_eq_right hh, Nat.mod_eq_of_lt hj, min_eq_right hq₁', max_eq_right hq₀']
  refine ⟨g, uniform_upper_of_effective (f := g) (hn n le_rfl), ?_⟩
  filter_upwards [eventually_ge_atTop n] with h hh
  exact fun j _ hj q hq₀ hq₁ => hagree h hh j hj q hq₀ hq₁

end Networks.Range
