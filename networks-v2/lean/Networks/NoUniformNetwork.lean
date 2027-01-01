import Networks.NoUniform
import Networks.GapAugEncodeCodec
import Networks.CutSource

/-! No uniform network synthesis even with a direct source-to-sink link.
Interpret arbitrary finite rational tables by the same decoder as the
approximation problem. The only necessary estimate uses source gains. -/

noncomputable section
namespace Networks.NoUniform
open Capacity GapAugEncode
open Nat.Partrec (Code)

/-- An integer bound on the absolute value of a signed rational code. -/
def magnitude (q : QCode) : ℕ := q.1 + q.2.1

theorem magnitude_bound (q : QCode) : |(q.val : ℝ)| ≤ (magnitude q : ℝ) := by
  simp only [magnitude, QCode.val, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one, Nat.cast_add, abs_div]
  rw [abs_of_pos (show 0 < (q.2.2 : ℝ) + 1 by positivity)]
  exact (div_le_self (abs_nonneg _) (by simp)).trans (by
    simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (q.1 : ℝ) by positivity),abs_of_nonneg (show (0 : ℝ) ≤ (q.2.1 : ℝ) by positivity)] using
      abs_sub (q.1 : ℝ) (q.2.1 : ℝ))

def rowBound (r : Row) : ℕ := magnitude r.2.1

def sourceMax (d : Network) : ℕ := magnitude d.2.1 + (d.2.2.map rowBound).sum

theorem sourceMax_comp : Computable sourceMax := by
  have hm : Primrec magnitude := Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hr : Primrec rowBound := hm.comp (Primrec.fst.comp Primrec.snd)
  have h : Primrec (fun d : Network => (d.2.2.map rowBound).sum) :=
    Primrec.list_sum (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (hr.comp Primrec.snd).to₂)
  exact (Primrec.nat_add.comp (hm.comp (Primrec.fst.comp Primrec.snd)) h).to_comp

private theorem getD_bound (rows : List Row) (i : ℕ) :
    rowBound (rows.getD i (0,natCode 0,natCode 0,[])) ≤ (rows.map rowBound).sum := by
  induction rows generalizing i with
  | nil => simp [List.getD,rowBound,magnitude,natCode]
  | cons r rs ih =>
    cases i with
    | zero => simp [List.getD]
    | succ i =>
      simpa [List.getD] using (ih i).trans (Nat.le_add_left _ (rowBound r))

def physical (d : Network) : FullRelayChannel (Fin d.1) :=
  (decode d).withDirect d.2.1.val

def upper (d : Network) : ℕ := (d.1 + 1) * (sourceMax d * sourceMax d)

theorem upper_comp : Computable upper :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1))
    (Primrec.nat_mul.to_comp.comp sourceMax_comp sourceMax_comp)

private theorem norm_bound (d : Network) : ‖(physical d).sourceGainVector‖ ^ 2 ≤ (upper d : ℝ) := by
  have hs (i : Fin d.1) : |((physical d).source i : ℝ)| ≤ (sourceMax d : ℝ) := by
    refine (magnitude_bound (rowAt d i).2.1).trans (Nat.cast_le.mpr ?_)
    exact (getD_bound d.2.2 i).trans (Nat.le_add_left _ _)
  have hd : |((physical d).direct : ℝ)| ≤ (sourceMax d : ℝ) :=
    (magnitude_bound d.2.1).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  rw [FullRelayChannel.sourceGainVector_norm_sq]
  have sq {x : ℝ} (h : |x| ≤ (sourceMax d : ℝ)) : x ^ 2 ≤ (sourceMax d : ℝ)^2 :=
    (sq_abs x) ▸ pow_le_pow_left₀ (abs_nonneg x) h 2
  refine (add_le_add (sq hd) (Finset.sum_le_sum (fun i _ => sq (hs i)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,upper,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem upper_bounds (d : Network) :
    (physical d).capacity / Real.log 2 ≤ upper d ∧
    (physical d).averageCapacity / Real.log 2 ≤ upper d := by
  have h : (physical d).sourceCutNats / Real.log 2 ≤ upper d := by
    have hp : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hlog
    have hl : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    unfold FullRelayChannel.sourceCutNats
    rw [div_div,div_le_iff₀ (by positivity)]
    refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hl)
    have ht := Real.log_le_sub_one_of_pos
      (show 0 < 1 + ‖(physical d).sourceGainVector‖ ^ 2 by positivity)
    linarith only [ht,norm_bound d]
  exact ⟨(div_le_div_of_nonneg_right (physical d).capacity_le_sourceCut
      (Real.log_nonneg (by norm_num))).trans h,
    (div_le_div_of_nonneg_right (physical d).averageCapacity_le_sourceCut
      (Real.log_nonneg (by norm_num))).trans h⟩

theorem no_uniform_network :
    ¬ ∃ build : ℕ →. Network, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ d ∈ build (Encodable.encode c), (physical d).capacity / Real.log 2 = x :=
  no_realizer (fun d => (physical d).capacity / Real.log 2) upper upper_comp
    (fun d => (upper_bounds d).1)

theorem no_uniform_average_network :
    ¬ ∃ build : ℕ →. Network, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ d ∈ build (Encodable.encode c), (physical d).averageCapacity / Real.log 2 = x :=
  no_realizer (fun d => (physical d).averageCapacity / Real.log 2) upper upper_comp
    (fun d => (upper_bounds d).2)

end Networks.NoUniform

#print axioms Networks.NoUniform.no_uniform_network
#print axioms Networks.NoUniform.no_uniform_average_network

