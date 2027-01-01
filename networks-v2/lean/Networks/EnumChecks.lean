import Networks.EnumNetwork
import Networks.EnumCompactLabels

/-!
Boundary checks for lower enumeration. In particular a zero-length input
or an empty list of paths cannot certify a positive rate. A network with
no gain out of its source prints exactly zero at every stage.
-/
noncomputable section
namespace Networks.Enum

open Capacity GapAugEncode MeasureTheory

variable {ι : Type} [Fintype ι] {H : FullRelayChannel ι} {d : Table.Net}
    {m n N : ℕ} {p : Fin N → Path ι n}

/-- The conditional box masses are divided by the entire alphabet, including
any messages that have no listed successful path. -/
theorem valid_mass_le_one (v : Valid H m p) : mass m p ≤ 1 := by
  obtain ⟨c,_,_,he⟩ := witness_error v
  exact sub_nonneg.mp ((show 0 ≤ H.error c from ENNReal.toReal_nonneg).trans he)

private theorem zero_length_mass {p : Fin N → Path ι 0} (v : Valid H m p) :
    mass m p ≤ 1 / (m : ℝ) := by
  have hs : Subsingleton (Fin N) := by
    refine ⟨fun a b => ?_⟩
    by_contra hne
    by_cases h : (p a).msg = (p b).msg
    · obtain ⟨_,t,_⟩ := v.disjoint a b hne h
      exact Fin.elim0 t
    · obtain ⟨t,_⟩ := v.sink a b h
      exact Fin.elim0 t
  have hn : N ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hs
  simp only [mass, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)

/-- We need no special case in the search for zero block length or a
one-symbol alphabet. The strict lower tests already exclude them. -/
theorem positive_certificate {t : ℝ} (v : Valid H m p) (ht : 1 - t < mass m p)
    (hr : 0 < certRate m n t) :
    0 < t ∧ t < 1 / 2 ∧ 2 < m ∧ 0 < n ∧ 0 < N := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht0 : 0 < t := by linarith [valid_mass_le_one v]
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast v.pos)
  rw [certRate, lt_div_iff₀ hlog, zero_mul, lt_div_iff₀ (by positivity), zero_mul] at hr
  have ht1 : t < 1 / 2 := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - 2*t ≤ 0) hlm]
  have hm : 2 < m := by
    by_contra! h
    have := Real.log_le_log (by exact_mod_cast v.pos : 0 < (m : ℝ))
      (show (m : ℝ) ≤ 2 by exact_mod_cast h)
    nlinarith
  refine ⟨ht0,ht1,hm,?_,?_⟩
  · by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have h := (zero_length_mass v).trans (one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hm.le))
    linarith
  · by_contra! hN
    obtain rfl := Nat.eq_zero_of_le_zero hN
    have h : mass m p = 0 := by simp [mass]
    linarith

theorem positive_request (h : Represents d H) {a : Request} (ha : accept (d,a) = true)
    (hr : 0 < certRate a.1.m a.1.n a.2.1.val) :
    0 < (a.2.1.val : ℝ) ∧ (a.2.1.val : ℝ) < 1 / 2 ∧
      2 < a.1.m ∧ 0 < a.1.n ∧ 0 < a.1.N := by
  obtain ⟨e,h0,hg⟩ := h
  obtain ⟨r,t,k⟩ := a
  obtain ⟨hcheck,hm⟩ := Bool.and_eq_true_iff.mp ha
  exact positive_certificate ((Table.test_iff H d e h0 hg r).mp hcheck)
    ((Table.massTestRaw_iff_by d e r t).mp ⟨k,hm⟩) hr

theorem no_source_bounds (h : Represents d H) (h0 : H.direct = 0)
    (hs : ∀ i, H.source i = 0) (k : ℕ) :
    (bitBounds (d,k)).val = 0 := by
  have hcap : H.capacity ≤ 0 := by
    refine H.capacity_le_sourceCut.trans ?_
    simp [FullRelayChannel.sourceCutNats, H.sourceGainVector_norm_sq, h0, hs]
  apply (Rat.cast_eq_zero (α := ℝ)).mp
  refine le_antisymm ?_ ((bitBounds_zero d).symm.le.trans (bitBounds_mono d (Nat.zero_le k)))
  exact ((bitBounds_spec h).2.1 (Set.mem_range_self k)).trans
    (div_nonpos_of_nonpos_of_nonneg hcap (Real.log_nonneg (by norm_num)))

/-- With no relays the direct gain still occupies the source column. -/
theorem direct_only_bound (d : Network) (hd : d.1 = 0) (k : ℕ) :
    ((networkBits (d,k)).val : ℝ) ≤
      Real.log (1 + (d.2.1.val : ℝ) ^ 2) / 2 / Real.log 2 := by
  let H := (decode d).withDirect d.2.1.val
  have he : IsEmpty (Fin d.1) := by rw [hd]; infer_instance
  have hu : H.sourceCutNats = Real.log (1 + (d.2.1.val : ℝ) ^ 2) / 2 := by
    rw [FullRelayChannel.sourceCutNats, H.sourceGainVector_norm_sq, Fintype.sum_empty, add_zero]
    rfl
  exact ((networkBits_spec d).2.1 (Set.mem_range_self k)).trans
    (div_le_div_of_nonneg_right (H.capacity_le_sourceCut.trans_eq hu)
      (Real.log_nonneg (by norm_num)))

end Networks.Enum

#print axioms Networks.Enum.positive_request
#print axioms Networks.Enum.no_source_bounds
#print axioms Networks.Enum.direct_only_bound
