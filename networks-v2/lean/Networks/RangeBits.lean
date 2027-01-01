import Networks.RangeExact

/-! Changing the unit of the fixed-wiring range theorem. -/

namespace Networks.Range

open Filter Capacity
open scoped Topology

private def shift (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0, 4, 0) (fun _ q => QCode.mul q (1, 0, 1)) n

private theorem shift_comp : Computable shift :=
  Computable.nat_rec (h := fun _ p => QCode.mul p.2 (1, 0, 1))
    Computable.id (Computable.const (0, 4, 0))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (1, 0, 1))).to₂

private theorem shift_val (n : ℕ) : ((shift n).val : ℝ) = -4 * (1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num [shift,QCode.val]
  | succ n ih =>
    change ((QCode.mul (shift n) (1,0,1)).val : ℝ) = _
    rw [QCode.val_mul, Rat.cast_mul, ih, pow_succ]
    norm_num [QCode.val]
    ring

/-- Subtracting four times the Cauchy error makes the entire rational
sequence increasing, without a running-maximum search. -/
theorem leftCE_of_computable {x : ℝ} (hx : IsComputableReal x) : LeftCE x := by
  obtain ⟨q,hq,herr⟩ := hx
  let f (n : ℕ) : ℝ := ((QCode.add (q n) (shift n)).val : ℝ)
  have he (n : ℕ) : f n = (q n).val + -4 * (1/2 : ℝ)^n := by
    unfold f
    rw [QCode.val_add, Rat.cast_add,shift_val]
  have hm : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    have hu := (abs_le.mp (herr n)).2
    have hl := (abs_le.mp (herr (n+1))).1
    rw [pow_succ] at hl
    rw [he, he, pow_succ]
    linarith [show 0 ≤ (1/2 : ℝ)^n by positivity]
  have ht : Tendsto f atTop (𝓝 x) := by
    have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hq' : Tendsto (fun n => ((q n).val : ℝ)) atTop (𝓝 x) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
        simpa [Real.dist_eq] using herr n) hp
    have ht' := hq'.add (hp.const_mul (-4))
    simp only [mul_zero,add_zero] at ht'
    exact ht'.congr' (Eventually.of_forall fun n => (he n).symm)
  exact ⟨_,QCode.add_comp.comp hq shift_comp,hm,isLUB_of_tendsto_atTop hm ht⟩

private def posPart (q : QCode) : QCode :=
  cond (decide (q.val < QCode.val (0,0,0))) (0,0,0) q

private theorem posPart_comp : Computable posPart :=
  Computable.cond (QCode.lt_comp.comp Computable.id (Computable.const (0,0,0)))
    (Computable.const (0,0,0)) Computable.id

private theorem posPart_val (q : QCode) : ((posPart q).val : ℝ) = max (q.val : ℝ) 0 := by
  have he : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
  by_cases h : q.val < 0
  · simp [posPart,he,h,max_eq_right (show (q.val : ℝ) ≤ 0 by exact_mod_cast h.le)]
  · simp [posPart,he,h,max_eq_left (show (0 : ℝ) ≤ q.val by exact_mod_cast le_of_not_gt h)]

theorem leftCE_mul_nonneg {x y : ℝ} (hx : LeftCE x) (hy : LeftCE y)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) : LeftCE (x * y) := by
  obtain ⟨q,hq,mq,sq⟩ := hx
  obtain ⟨r,hr,mr,sr⟩ := hy
  let f (n : ℕ) := QCode.mul (posPart (q n)) (posPart (r n))
  have he (n : ℕ) : ((f n).val : ℝ) = max ((q n).val : ℝ) 0 * max ((r n).val : ℝ) 0 := by
    unfold f
    rw [QCode.val_mul, Rat.cast_mul,posPart_val,posPart_val]
  have hm : Monotone (fun n => ((f n).val : ℝ)) := by
    intro i j hij
    change ((f i).val : ℝ) ≤ (f j).val
    rw [he,he]
    exact mul_le_mul (max_le_max (mq hij) le_rfl) (max_le_max (mr hij) le_rfl)
      (le_max_right _ _) (le_max_right _ _)
  have ht : Tendsto (fun n => ((f n).val : ℝ)) atTop (𝓝 (x * y)) := by
    have hq' := (tendsto_atTop_isLUB mq sq).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hr' := (tendsto_atTop_isLUB mr sr).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left hx'] at hq'
    rw [max_eq_left hy'] at hr'
    exact (hq'.mul hr').congr' (Eventually.of_forall fun n => (he n).symm)
  exact ⟨f,QCode.mul_comp.comp (posPart_comp.comp hq) (posPart_comp.comp hr),
    hm,isLUB_of_tendsto_atTop hm ht⟩

/-- The same topology suffices if all rates are expressed in bits per use. -/
theorem exact_range_bits {k : ℕ} (hk : 0 < k) {H₀ : ScalarIC (Fin k)} (hc : CoreFamily H₀)
    (hp : RelayInputs k) (A : ℝ) (ha : 0 ≤ A) (hl : LeftCE A) :
    ∃ H : RelayChannel (ExactNode k), ((exactWiring H₀).atRate A).Fits H ∧
      H.capacity / Real.log 2 = A ∧ H.averageCapacity / Real.log 2 = A ∧
      H.maximalCapacity / Real.log 2 = A := by
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := leftCE_mul_nonneg hl (leftCE_of_computable IsComputableReal.log_two) ha hd.le
  obtain ⟨H,hw,h1,h2,h3⟩ := exact_range hk hc hp _ (mul_nonneg ha hd.le) he
  have hpos : 0 < A * Real.log 2 ↔ 0 < A := mul_pos_iff_of_pos_right hd
  refine ⟨H,?_,?_⟩
  · simpa only [Wiring.atRate,hpos] using hw
  · simp [h1,h2,h3,mul_div_cancel_right₀ _ hd.ne']

end Networks.Range

