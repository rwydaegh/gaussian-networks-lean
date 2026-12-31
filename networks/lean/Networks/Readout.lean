import Networks.Inverse
import Networks.Slope

/-!
# Recovering the rank from the W rate

For rational `a` and a trial `c = m / D` in the interval `0 < c < a < 1`,
the value `exp (W a c) ^ D` is rational.
A Cauchy name for `exp (W a x)` therefore lets us certify either strict
inequality at `c` by integer powers and rational comparisons. We search
over pairs of trials and precisions together, so equality at any one
trial cannot block the computation.
-/

noncomputable section

namespace Networks

open Capacity

namespace Readout

private def power (q : QCode) : ℕ → QCode
  | 0 => (1, 0, 0)
  | n + 1 => QCode.mul (power q n) q

private theorem power_comp : Computable₂ power := by
  have step : Computable₂ (fun p : QCode × ℕ => fun s : ℕ × QCode =>
      QCode.mul s.2 p.1) :=
    Computable₂.mk (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (1, 0, 0)) step).of_eq fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun q => QCode.mul q p.1) ih

private theorem power_val (q : QCode) (n : ℕ) :
    ((power q n).val : ℝ) = (q.val : ℝ)^n := by
  induction n with
  | zero => norm_num [power, QCode.val]
  | succ n ih =>
    change ((QCode.mul (power q n) q).val : ℝ) = _
    rw [QCode.val_mul, Rat.cast_mul, ih, pow_succ]

private def dyadic (n : ℕ) := power (1, 0, 1) n

private theorem dyadic_comp : Computable dyadic :=
  power_comp.comp (Computable.const _) Computable.id

private theorem dyadic_val (n : ℕ) : ((dyadic n).val : ℝ) = (1/2 : ℝ)^n := by
  rw [dyadic, power_val]
  norm_num [QCode.val]

/-- Search over all coded trials. Every test is total, including the ones
that fail to certify a strict inequality at the proposed precision. -/
private theorem search {A : Type} [Denumerable A] {test : ℕ → A → Bool}
    (ht : Computable₂ test) (h : ∀ n, ∃ a, test n a = true) :
    ∃ g : ℕ → A, Computable g ∧ ∀ n, test n (g n) = true := by
  let t (n j : ℕ) := test n (Denumerable.ofNat A j)
  have hc : Computable₂ t := Computable₂.mk (ht.comp Computable.fst
    ((Primrec.ofNat A).to_comp.comp Computable.snd))
  have hr : Partrec fun n => Nat.rfind (t n) := Partrec.rfind
    (Partrec.some.comp (show Computable fun p : ℕ × ℕ => t p.1 p.2 from hc)).to₂
  have hm (n : ℕ) : ∃ j, j ∈ Nat.rfind (t n) := by
    obtain ⟨a, ha⟩ := h n
    have hu : t n (Encodable.encode a) = true := by
      simpa only [t, Denumerable.ofNat_encode] using ha
    obtain ⟨j, hj, _⟩ := Nat.rfind_min' hu
    exact ⟨j, hj⟩
  choose g hg using hm
  exact ⟨_, (Primrec.ofNat A).to_comp.comp (hr.of_eq_tot hg), fun n =>
    (Part.mem_some_iff.mp (Nat.rfind_spec (hg n))).symm⟩

private abbrev Trial := (QCode × ℕ) × (QCode × ℕ)

private theorem of_cuts {a x : ℝ} (hx : 0 < x) (hxa : x < a)
    {lo hi : QCode → ℕ → Bool} (hl : Computable₂ lo) (hu : Computable₂ hi)
    (hlo : ∀ c, (∃ i, lo c i = true) ↔ 0 < (c.val : ℝ) ∧ (c.val : ℝ) < x)
    (hhi : ∀ c, (∃ i, hi c i = true) ↔ x < (c.val : ℝ) ∧ (c.val : ℝ) < a) :
    IsComputableReal x := by
  let test (n : ℕ) (u : Trial) := lo u.1.1 u.1.2 && hi u.2.1 u.2.2 &&
    decide (u.2.1.val < (QCode.add u.1.1 (dyadic n)).val)
  have ht : Computable₂ test := by
    have h₁ : Computable (fun p : ℕ × Trial => p.2.1) := Computable.fst.comp Computable.snd
    have h₂ : Computable (fun p : ℕ × Trial => p.2.2) := Computable.snd.comp Computable.snd
    exact Computable₂.mk (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp (hl.comp (Computable.fst.comp h₁) (Computable.snd.comp h₁))
        (hu.comp (Computable.fst.comp h₂) (Computable.snd.comp h₂)))
      (QCode.lt_comp.comp (Computable.fst.comp h₂)
        (QCode.add_comp.comp (Computable.fst.comp h₁) (dyadic_comp.comp Computable.fst))))
  have spec (n : ℕ) (u : Trial) : test n u = true ↔
      (lo u.1.1 u.1.2 = true ∧ hi u.2.1 u.2.2 = true) ∧
        (u.2.1.val : ℝ) < (u.1.1.val : ℝ) + (1/2 : ℝ)^n := by
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ),
      QCode.val_add, Rat.cast_add, dyadic_val]
  have ok (n : ℕ) : ∃ u, test n u = true := by
    have hp : (0 : ℝ) < (1/2 : ℝ)^n := by positivity
    obtain ⟨v, hv, hvx⟩ := exists_rat_btwn (max_lt hx (sub_lt_self x hp))
    obtain ⟨c, rfl⟩ := QCode.surjective_val v
    obtain ⟨hc, hc'⟩ := max_lt_iff.mp hv
    obtain ⟨w, hw, hw'⟩ := exists_rat_btwn (lt_min hxa (sub_lt_iff_lt_add.mp hc'))
    obtain ⟨d, rfl⟩ := QCode.surjective_val w
    obtain ⟨hd, hd'⟩ := lt_min_iff.mp hw'
    obtain ⟨i, hi⟩ := (hlo c).mpr ⟨hc, hvx⟩
    obtain ⟨j, hj⟩ := (hhi d).mpr ⟨hw, hd⟩
    exact ⟨((c, i), (d, j)), (spec _ _).mpr ⟨⟨hi, hj⟩, hd'⟩⟩
  obtain ⟨g, hg, good⟩ := search ht ok
  refine ⟨fun n => (g n).1.1, Computable.fst.comp (Computable.fst.comp hg), fun n => ?_⟩
  obtain ⟨⟨hl, hu⟩, hb⟩ := (spec _ _).mp (good n)
  have hlx := ((hlo _).mp ⟨_, hl⟩).2
  have hxu := ((hhi _).mp ⟨_, hu⟩).1
  rw [abs_of_neg (sub_neg.mpr hlx)]
  linarith

/-! ## Exact powers at a rational trial -/

private def den (c : QCode) := c.2.2 + 1
private def num (c : QCode) := c.1 - c.2.1

private theorem den_comp : Computable den :=
  Computable.succ.comp (Computable.snd.comp Computable.snd)

private theorem num_comp : Computable num :=
  Primrec.nat_sub.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)

private theorem den_pos (c : QCode) : 0 < den c := Nat.succ_pos _

private theorem num_eq {c : QCode} (hc : 0 < (c.val : ℝ)) :
    (den c : ℝ) * c.val = (num c : ℝ) := by
  have he : (den c : ℝ) * c.val = (c.1 : ℝ) - c.2.1 := by
    rw [QCode.val, den]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  have hp := mul_pos (Nat.cast_pos.mpr (den_pos c) : (0 : ℝ) < den c) hc
  rw [he] at hp
  have hlt : c.2.1 < c.1 := by exact_mod_cast sub_pos.mp hp
  rw [he, num, Nat.cast_sub hlt.le]

private def factor (b : QCode) (D n : ℕ) :=
  power (QCode.add (1, 0, 0) (QCode.mul b (D, 0, n-1))) n

private theorem factor_comp (b : QCode) : Computable₂ (factor b) :=
  Computable₂.mk (power_comp.comp (QCode.add_comp.comp (Computable.const _)
    (QCode.mul_comp.comp (Computable.const b)
      (Computable.fst.pair ((Computable.const 0).pair (Computable.pred.comp Computable.snd)))))
    Computable.snd)

private theorem factor_val {b : QCode} {D n : ℕ} {y : ℝ}
    (hb : 0 < (b.val : ℝ)) (hy : 0 < y) (hd : 0 < D) (he : (D : ℝ) * y = n) :
    ((factor b D n).val : ℝ) =
      Real.exp ((D : ℝ) * (y * Real.log (1 + (b.val : ℝ) / y))) := by
  have hn : 0 < n := Nat.cast_pos.mp (he ▸ mul_pos (Nat.cast_pos.mpr hd) hy)
  have hc : (QCode.val (D, 0, n-1) : ℝ) = y⁻¹ := by
    simp only [QCode.val, Nat.cast_zero, sub_zero, ← Nat.cast_add_one, Nat.sub_add_cancel hn]
    push_cast
    rw [← he]
    field_simp
  have ho : (QCode.val (1, 0, 0) : ℝ) = 1 := by norm_num [QCode.val]
  rw [factor, power_val, QCode.val_add, Rat.cast_add, QCode.val_mul, Rat.cast_mul, ho, hc,
    ← div_eq_mul_inv, ← mul_assoc, he, Real.exp_nat_mul, Real.exp_log (by positivity)]

private def complement (a : QCode) := QCode.add (1, 0, 0) (QCode.mul (0, 1, 0) a)

private theorem complement_val (a : QCode) : ((complement a).val : ℝ) = 1 - (a.val : ℝ) := by
  rw [complement, QCode.val_add, QCode.val_mul]
  norm_num [QCode.val]
  ring

private def trialPower (a c : QCode) :=
  QCode.mul (factor a (den c) (num c))
    (factor (complement a) (den c) (den c - num c))

private theorem trialPower_comp (a : QCode) : Computable (trialPower a) :=
  QCode.mul_comp.comp ((factor_comp a).comp den_comp num_comp)
    ((factor_comp (complement a)).comp den_comp (Primrec.nat_sub.to_comp.comp den_comp num_comp))

private theorem trialPower_val {a c : QCode} (ha : (a.val : ℝ) < 1)
    (hc : (c.val : ℝ) ∈ Set.Ioo 0 (a.val : ℝ)) :
    ((trialPower a c).val : ℝ) = Real.exp (W a.val c.val) ^ den c := by
  have he := num_eq hc.1
  have hlt : num c < den c := by
    have h := mul_lt_mul_of_pos_left (hc.2.trans ha)
      (Nat.cast_pos.mpr (den_pos c) : (0 : ℝ) < den c)
    rw [he, mul_one] at h
    exact_mod_cast h
  have he' : (den c : ℝ) * (1 - (c.val : ℝ)) = ((den c - num c : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, he, Nat.cast_sub hlt.le]
  have hb : 0 < ((complement a).val : ℝ) := by rw [complement_val]; exact sub_pos.mpr ha
  rw [trialPower, QCode.val_mul, Rat.cast_mul, factor_val (hc.1.trans hc.2) hc.1 (den_pos c) he,
    factor_val hb (sub_pos.mpr (hc.2.trans ha)) (den_pos c) he', complement_val, ← Real.exp_add,
    ← mul_add, W, Real.exp_nat_mul]

/-! ## Comparing a trial with a rational bound -/

private def positive (c : QCode) := decide ((QCode.val (0, 0, 0)) < c.val)

private theorem positive_comp : Computable positive :=
  QCode.lt_comp.comp (Computable.const _) Computable.id

private theorem positive_iff (c : QCode) : positive c = true ↔ 0 < (c.val : ℝ) := by
  rw [positive, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  norm_num [QCode.val]

/-- A lower trial must lie below a positive lower bound. An upper trial
must lie above a positive upper bound. -/
private def accept (a : QCode) (lower : Bool) (c b : QCode) : Bool :=
  positive c && (decide (c.val < a.val) && (positive b &&
    cond lower (decide ((trialPower a c).val < (power b (den c)).val))
      (decide ((power b (den c)).val < (trialPower a c).val))))

private theorem accept_comp (a : QCode) (lower : Bool) : Computable₂ (accept a lower) := by
  have hp : Computable (fun p : QCode × QCode => trialPower a p.1) :=
    (trialPower_comp a).comp Computable.fst
  have hq : Computable (fun p : QCode × QCode => power p.2 (den p.1)) :=
    power_comp.comp Computable.snd (den_comp.comp Computable.fst)
  exact Computable₂.mk (Primrec.and.to_comp.comp (positive_comp.comp Computable.fst)
    (Primrec.and.to_comp.comp (QCode.lt_comp.comp Computable.fst (Computable.const a))
      (Primrec.and.to_comp.comp (positive_comp.comp Computable.snd)
        ((Computable.const lower).cond (QCode.lt_comp.comp hp hq) (QCode.lt_comp.comp hq hp)))))

private theorem accept_iff {a : QCode} (ha : (a.val : ℝ) < 1) (lower : Bool) (c b : QCode) :
    accept a lower c b = true ↔
      (c.val : ℝ) ∈ Set.Ioo 0 (a.val : ℝ) ∧ 0 < (b.val : ℝ) ∧
        cond lower (Real.exp (W a.val c.val) < (b.val : ℝ))
          ((b.val : ℝ) < Real.exp (W a.val c.val)) := by
  simp only [accept, Bool.and_eq_true, positive_iff, Set.mem_Ioo, and_assoc,
    decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  refine and_congr_right fun hc => and_congr_right fun hca => and_congr_right fun hb => ?_
  cases lower <;> simp only [Bool.cond_true, Bool.cond_false, decide_eq_true_eq,
    trialPower_val ha ⟨hc, hca⟩, power_val]
  · exact pow_lt_pow_iff_left₀ hb.le (Real.exp_pos _).le (den_pos _).ne'
  · exact pow_lt_pow_iff_left₀ (Real.exp_pos _).le hb.le (den_pos _).ne'

private def below (q : ℕ → QCode) (n : ℕ) :=
  QCode.add (q n) (QCode.mul (0, 1, 0) (dyadic n))

private def above (q : ℕ → QCode) (n : ℕ) := QCode.add (q n) (dyadic n)

private theorem below_comp {q : ℕ → QCode} (hq : Computable q) : Computable (below q) :=
  QCode.add_comp.comp hq (QCode.mul_comp.comp (Computable.const _) dyadic_comp)

private theorem above_comp {q : ℕ → QCode} (hq : Computable q) : Computable (above q) :=
  QCode.add_comp.comp hq dyadic_comp

private theorem below_val (q : ℕ → QCode) (n : ℕ) :
    ((below q n).val : ℝ) = ((q n).val : ℝ) - (1/2 : ℝ)^n := by
  rw [below, QCode.val_add, Rat.cast_add, QCode.val_mul, Rat.cast_mul, dyadic_val]
  norm_num [QCode.val, sub_eq_add_neg]

private theorem above_val (q : ℕ → QCode) (n : ℕ) :
    ((above q n).val : ℝ) = ((q n).val : ℝ) + (1/2 : ℝ)^n := by
  rw [above, QCode.val_add, Rat.cast_add, dyadic_val]

/-- Both cuts are enumerable from a name for the exponential of the rate. -/
private theorem inverse {a : QCode} {x : ℝ} (hx : 0 < x)
    (hxa : x < (a.val : ℝ)) (ha : (a.val : ℝ) < 1)
    (h : IsComputableReal (Real.exp (W a.val x))) : IsComputableReal x := by
  obtain ⟨q, hq, err⟩ := h
  have hm := W_strictMonoOn (hx.trans hxa) ha
  have hx' : x ∈ Set.Ioo 0 (a.val : ℝ) := ⟨hx, hxa⟩
  let lo (c : QCode) (i : ℕ) := accept a true c (below q i)
  let hi (c : QCode) (i : ℕ) := accept a false c (above q i)
  have hl : Computable₂ lo := Computable₂.mk ((accept_comp a true).comp
    Computable.fst ((below_comp hq).comp Computable.snd))
  have hu : Computable₂ hi := Computable₂.mk ((accept_comp a false).comp
    Computable.fst ((above_comp hq).comp Computable.snd))
  refine of_cuts hx hxa hl hu ?_ ?_
  · intro c
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hc, _, hlt⟩ := (accept_iff ha true c (below q i)).mp hi
      rw [Bool.cond_true, below_val] at hlt
      refine ⟨hc.1, (hm.lt_iff_lt hc hx').mp (Real.exp_lt_exp.mp ?_)⟩
      linarith only [hlt, (abs_le.mp (err i)).2]
    · rintro ⟨hc, hcx⟩
      have hc' : (c.val : ℝ) ∈ Set.Ioo 0 (a.val : ℝ) := ⟨hc, hcx.trans hxa⟩
      have hlt := Real.exp_lt_exp.mpr (hm hc' hx' hcx)
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hlt))
        (by norm_num : (1/2 : ℝ) < 1)
      have hbound : Real.exp (W a.val c.val) < ((below q i).val : ℝ) := by
        rw [below_val]
        linarith only [hi, (abs_le.mp (err i)).1]
      exact ⟨i, (accept_iff ha true c _).mpr ⟨hc', (Real.exp_pos _).trans hbound, hbound⟩⟩
  · intro c
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hc, _, hlt⟩ := (accept_iff ha false c (above q i)).mp hi
      rw [Bool.cond_false, above_val] at hlt
      refine ⟨(hm.lt_iff_lt hx' hc).mp (Real.exp_lt_exp.mp ?_), hc.2⟩
      linarith only [hlt, (abs_le.mp (err i)).1]
    · rintro ⟨hxc, hca⟩
      have hc' : (c.val : ℝ) ∈ Set.Ioo 0 (a.val : ℝ) := ⟨hx.trans hxc, hca⟩
      have hlt := Real.exp_lt_exp.mpr (hm hx' hc' hxc)
      obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hlt))
        (by norm_num : (1/2 : ℝ) < 1)
      refine ⟨i, (accept_iff ha false c _).mpr ⟨hc', ?_, ?_⟩⟩
      · rw [above_val]
        linarith only [Real.exp_pos (W a.val x), (abs_le.mp (err i)).1]
      · rw [Bool.cond_false, above_val]
        linarith only [hi, (abs_le.mp (err i)).2]

end Readout

/-- For computable calibration and rank in the open unit interval,
the two Gaussian terms are computable. -/
theorem W_computable {a x : ℝ} (ha : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hx1 : x < 1)
    (hca : IsComputableReal a) (hcx : IsComputableReal x) : IsComputableReal (W a x) := by
  have hca' := IsComputableReal.one.sub hca
  have hcx' := IsComputableReal.one.sub hcx
  have h1 := (IsComputableReal.one.add (hca.div hcx hx.ne')).log (by positivity)
  have h2 := (IsComputableReal.one.add (hca'.div hcx' (sub_pos.mpr hx1).ne')).log
    (add_pos zero_lt_one (div_pos (sub_pos.mpr ha1) (sub_pos.mpr hx1)))
  exact (hcx.mul h1).add (hcx'.mul h2)

/-- The increasing branch of `W` for rational calibration preserves and
reflects computability of individual reals. -/
theorem W_computable_iff {a : ℚ} {x : ℝ} (hx : 0 < x) (hxa : x < (a : ℝ))
    (ha : (a : ℝ) < 1) : IsComputableReal (W a x) ↔ IsComputableReal x := by
  constructor
  · obtain ⟨c, rfl⟩ := QCode.surjective_val a
    exact fun h => Readout.inverse hx hxa ha h.exp
  · exact W_computable (hx.trans hxa) ha hx (hxa.trans ha) (IsComputableReal.ratCast a)

theorem W_not_computable {a : ℚ} {x : ℝ} (hx : 0 < x) (hxa : x < (a : ℝ))
    (ha : (a : ℝ) < 1) (hn : ¬ IsComputableReal x) : ¬ IsComputableReal (W a x) :=
  mt (W_computable_iff hx hxa ha).mp hn

/-- Subtract the ordinary pairs and recover the unscaled rank from the
remaining copies of the distinguished pair. Rates are in nats. -/
theorem W_sum_not_computable (m : ℕ) {N : ℕ} (hN : 1 < N) {a b : ℚ} {u : ℝ}
    (ha : 1 / (N : ℝ) < (a : ℝ)) (ha1 : (a : ℝ) < 1) (hu : 0 < u)
    (hub : u / (N : ℝ) < (b : ℝ)) (hb1 : (b : ℝ) < 1) (hn : ¬ IsComputableReal u) :
    ¬ IsComputableReal (((m : ℝ) * (N : ℝ) * W a (1 / (N : ℝ)) +
      (N : ℝ) * W b (u / (N : ℝ))) / 2) := by
  intro hc
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have cN := IsComputableReal.natCast N
  have cA := (W_computable_iff (one_div_pos.mpr hp) ha ha1).mpr
    (IsComputableReal.one.div cN hp.ne')
  have old := ((IsComputableReal.natCast m).mul cN).mul cA
  have cB := ((IsComputableReal.two.mul hc).sub old).div cN hp.ne'
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_sub_cancel_left,
    mul_div_cancel_left₀ _ hp.ne'] at cB
  have cu := ((W_computable_iff (div_pos hu hp) hub hb1).mp cB).mul cN
  rw [div_mul_cancel₀ _ hp.ne'] at cu
  exact hn cu

end Networks

#print axioms Networks.W_computable_iff
#print axioms Networks.W_not_computable
#print axioms Networks.W_sum_not_computable
