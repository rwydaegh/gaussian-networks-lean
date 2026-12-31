import Networks.ExactLower
import Networks.Topology

/-!
Large digital gains for the exact network, with the correct simultaneous
senders at each receiver. The separation is fixed before the block length.
-/

noncomputable section
namespace Networks.Exact
open Letters.Channel MeasureTheory
open Networks.Parity (DecodesFamily superpose superpose_norm exists_digital_decoder coreRadius)
open scoped Classical

variable {κ : Type} {k : ℕ} {T C₀ K : ℝ}

theorem exists_large_gain {δ R : ℝ} (hd : 0 < δ) :
    ∃ r : ℚ, PosDyadic r ∧ 2 * R < (r : ℝ) * δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2 * R / δ))
  have hp : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hr := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  exact ⟨n, ⟨by exact_mod_cast hp, n, 0, by simp⟩, by simpa using hr⟩

/-- Successive decoding with positive dyadics, including valid default
gains for inactive indices. Adapted from Parity.digital_mac. -/
theorem positive_mac (s : Finset κ) {δ R : ℝ} (hd : 0 < δ) :
    ∃ r : κ → ℚ, (∀ i, PosDyadic (r i)) ∧ DecodesFamily s r δ R := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => ⟨by norm_num, 1, 0, by norm_num⟩, ?_⟩
    intro n hn A _ _ _ _ book hb hsep i hi
    simp at hi
  | @insert i s hi ih =>
    obtain ⟨r, hr, hdec⟩ := ih
    let B := ∑ j ∈ s, |(r j : ℝ)|
    obtain ⟨t, ht, hdom⟩ := exists_large_gain (R := B + R) hd
    let r' := Function.update r i t
    refine ⟨r', ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · simpa [r', hj] using ht
      · simpa [r', hj] using hr j
    intro n hn A _ _ _ _ book hb hsep j hj
    have hsplit (a : (i : κ) → A i) :
        superpose (insert i s) r' book a =
          (t : ℝ) • book i (a i) + superpose s r book a := by
      unfold superpose
      rw [Finset.sum_insert hi, show r' i = t from Function.update_self ..]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [r', show k ≠ i by rintro rfl; contradiction]
    obtain ⟨first, hm, hf⟩ := exists_digital_decoder (book i) t _
      ((B + R) * Real.sqrt n) (by exact_mod_cast ht.1.le) (hsep i) (by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hdom (by positivity))
    have hfirst (a : (i : κ) → A i) (z : Space n) (hz : ‖z‖ ≤ R * Real.sqrt n) :
        first (superpose (insert i s) r' book a + z) = a i := by
      rw [hsplit, add_assoc]
      apply hf
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (superpose_norm s r book a hb) hz)
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨first, hm, hfirst⟩
    obtain ⟨later, hl, hgood⟩ := hdec hn book hb hsep j hj
    refine ⟨fun y => later (y - (t : ℝ) • book i (first y)), ?_, ?_⟩
    · have hbook : Measurable (book i) := measurable_of_finite _
      exact hl.comp (measurable_id.sub ((hbook.comp hm).const_smul (t : ℝ)))
    intro a z hz
    dsimp only
    rw [hfirst a z hz, hsplit, add_assoc, add_sub_cancel_left]
    exact hgood a z hz

/-- For X, none means W, and a pair means the corresponding B. For U,
none means W, some none means J and some (some s) means B in row s.
For the sink, none is the optional branch, some none is Z and a triple
selects a D or Lout relay. -/
structure DigitalGains (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
    (δ R : ℝ) : Prop where
  source : 2 * R < (G.source : ℝ) * δ
  core : ∀ t i, 2 * R < (G.AtoE t i : ℝ) * δ
  localPair : ∀ t i, DecodesFamily Finset.univ
    (fun j : Bool => if j then G.AtoHL t i else G.BtoHL t i) δ R
  allB : DecodesFamily Finset.univ
    (fun j : Option (Fin k × Fin k) => j.elim G.WtoX fun v => G.BtoX v.1 v.2) δ R
  commonY : 2 * R < (G.WtoY : ℝ) * δ
  commonJ : 2 * (|(G.l : ℝ)| + R) < (G.WtoJ : ℝ) * δ
  column : ∀ t i, DecodesFamily (Finset.univ.erase (some (some t)))
    (fun j : Option (Option (Fin k)) => j.elim (G.WtoU t i) fun x =>
      x.elim (G.JtoU t i) (G.BtoU t i)) δ (coreRadius H i R)
  sink : DecodesFamily (if g = 0 then Finset.univ.erase none else Finset.univ)
    (fun j : Option (Option (Bool × Fin k × Fin k)) =>
      j.elim G.branchToSink fun x => x.elim G.ZtoSink fun t =>
        if t.1 then G.DtoSink t.2.1 t.2.2 else G.LoutToSink t.2.1 t.2.2) δ R

set_option maxHeartbeats 1000000 in
/-- Fixed gains suffice for every separated book. At J and U the
decoders allow the full residual from the simultaneous analog inputs. -/
theorem exists_digital_gains (A : Calibration k T C₀ K) (H : ScalarIC (Fin k)) (g : ℚ)
    {δ R : ℝ} (hd : 0 < δ) :
    ∃ G : Gains k (Fin k), G.PositiveDyadic ∧ Matched A G ∧ DigitalGains H G g δ R := by
  obtain ⟨r, hr, hdom⟩ := exists_large_gain (R := R) hd
  obtain ⟨w, hw, hwdom⟩ := exists_large_gain (R := |(A.l : ℝ)| + R) hd
  obtain ⟨l, hl, hpair⟩ := positive_mac (Finset.univ : Finset Bool) (R := R) hd
  obtain ⟨x, hx, hxdec⟩ := positive_mac (Finset.univ : Finset (Option (Fin k × Fin k)))
    (R := R) hd
  have hc (t i : Fin k) := positive_mac (Finset.univ.erase (some (some t)))
    (R := coreRadius H i R) hd
  choose u hu hudec using hc
  obtain ⟨s, hs, hsdec⟩ := positive_mac
    (if g = 0 then Finset.univ.erase none else Finset.univ :
      Finset (Option (Option (Bool × Fin k × Fin k)))) (R := R) hd
  let G : Gains k (Fin k) := {
    e := A.e, dg := A.dg, l := A.l, mu := A.u, b := A.b
    source := r, AtoE := fun _ _ => r
    AtoHL := fun _ _ => l true, BtoHL := fun _ _ => l false
    BtoX := fun t i => x (some (t, i)), WtoX := x none, WtoY := r, WtoJ := w
    WtoU := fun t i => u t i none, JtoU := fun t i => u t i (some none)
    BtoU := fun t i a => u t i (some (some a))
    DtoSink := fun t i => s (some (some (true, t, i)))
    LoutToSink := fun t i => s (some (some (false, t, i)))
    ZtoSink := s (some none), branchToSink := s none }
  refine ⟨G, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, hdom, fun _ _ => hdom, ?_, ?_, hdom,
    hwdom, ?_, ?_⟩
  · exact ⟨A.he, A.hd, A.hb, A.hl, A.hu, hr, fun _ _ => hr,
      fun _ _ => hl _, fun _ _ => hl _, fun _ _ => hx _, hx _, hr, hw,
      fun t i => hu t i _, fun t i => hu t i _, fun t i _ _ => hu t i _,
      fun _ _ => hs _, fun _ _ => hs _, hs _, hs _⟩
  · intro t i
    convert @hpair using 1
    funext j
    cases j <;> rfl
  · convert @hxdec using 1
    funext j
    cases j <;> rfl
  · intro t i
    convert @hudec t i using 1
    funext j
    rcases j with _ | (_ | a) <;> rfl
  · convert @hsdec using 1
    funext j
    rcases j with _ | (_ | ⟨j, a, i⟩)
    · rfl
    · rfl
    · cases j <;> rfl

end Networks.Exact
#print axioms Networks.Exact.exists_digital_gains
