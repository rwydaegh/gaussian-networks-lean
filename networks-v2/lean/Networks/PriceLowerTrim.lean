import Networks.PriceLowerTrimOne

/-!
For each sender, discard a unit vector whenever its image under one of
the original receiving projections has norm greater than δ. Each deletion
reduces the sum of incoming overlaps by at least δ²/d. Shrinking the
receiving projections afterwards preserves all the bounds.
-/

noncomputable section

namespace Networks.Price

open Letters.Channel Expansion.Projection
open scoped Matrix

namespace Trim

variable {ι : Type} {d : ℕ}

private theorem discard (hd : 0 < d) (P : ι → Assignment (Fin d)) (S : Finset ι)
    {δ : ℝ} (hδ : 0 < δ) (Q : Assignment (Fin d)) :
    ∃ R : Assignment (Fin d), R.val * Q.val = R.val ∧ rank R ≤ rank Q ∧
      δ ^ 2 * (rank Q - rank R) ≤ ∑ i ∈ S, overlap (P i) Q ∧
      ∀ i ∈ S, ∀ v : Space d, ‖v‖ = 1 → R.val.toEuclideanLin v = v →
        ‖(P i).val.toEuclideanLin v‖ ≤ δ := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨m, hm⟩ := exists_nat_gt (rank Q * d)
  induction m generalizing Q with
  | zero =>
    have h := overlap_nonneg Q Q
    rw [overlap, Q.property.2] at h
    exact (hm.not_ge (by simpa using mul_nonneg (show 0 ≤ rank Q from h) hd'.le)).elim
  | succ m ih =>
    by_cases h : ∀ i ∈ S, ∀ v : Space d, ‖v‖ = 1 → Q.val.toEuclideanLin v = v →
        ‖(P i).val.toEuclideanLin v‖ ≤ δ
    · refine ⟨Q, Q.property.2, le_rfl, ?_, h⟩
      rw [sub_self, mul_zero]
      exact Finset.sum_nonneg fun _ _ => overlap_nonneg _ _
    push Not at h
    obtain ⟨i, hi, v, hv, hq, hbad⟩ := h
    obtain ⟨R, hRQ, hR, hstep⟩ := remove Q v hv hq
    have hm' : rank R * d < (m : ℝ) := by
      rw [hR, sub_mul, div_mul_cancel₀ _ hd'.ne']
      rw [Nat.cast_succ] at hm
      linarith only [hm]
    obtain ⟨T, hTR, hT, hcharge, hgood⟩ := ih R hm'
    refine ⟨T, ?_, hT.trans (hR.trans_le (sub_le_self _ (by positivity))), ?_, hgood⟩
    · calc
        T.val * Q.val = T.val * R.val * Q.val := by rw [hTR]
        _ = T.val := by rw [Matrix.mul_assoc, hRQ, hTR]
    · have hp : δ ^ 2 * (1 / (d : ℝ)) ≤
          ∑ j ∈ S, ‖(P j).val.toEuclideanLin v‖ ^ 2 / d := by
        rw [← mul_div_assoc, mul_one]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.le hbad.le 2) hd'.le).trans
          (Finset.single_le_sum (f := fun j => ‖(P j).val.toEuclideanLin v‖ ^ 2 / d)
            (fun _ _ => by positivity) hi)
      simp_rw [hstep, Finset.sum_sub_distrib] at hcharge
      rw [hR] at hcharge
      linarith only [hcharge, hp]

private theorem scaled (P Q : Assignment (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v : Space d, ‖v‖ = 1 → Q.val.toEuclideanLin v = v →
      ‖P.val.toEuclideanLin v‖ ≤ δ) (u : Space d) :
    ‖P.val.toEuclideanLin (Q.val.toEuclideanLin u)‖ ≤ δ * ‖u‖ := by
  let v := Q.val.toEuclideanLin u
  have hv : Q.val.toEuclideanLin v = v := by
    ext i
    change (Q.val *ᵥ Q.val *ᵥ ⇑u) i = (Q.val *ᵥ ⇑u) i
    rw [Matrix.mulVec_mulVec, Q.property.2]
  refine le_trans (b := δ * ‖v‖) ?_ (mul_le_mul_of_nonneg_left (contraction Q u) hδ.le)
  change ‖P.val.toEuclideanLin v‖ ≤ _
  by_cases hz : v = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have hh := h (‖v‖⁻¹ • v) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
    (by rw [map_smul, hv])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_comm ‖v‖] at hh
  exact hh

end Trim

/-- Uniformly small leakage on all edges at a simultaneous rank witness. -/
theorem trim : Trim := by
  classical
  intro ι _ A x h δ hδ
  let a := (Fintype.card ι : ℝ)
  let ε := min (δ/2) (δ ^ 2 * (δ/2) / (a + 1))
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hε : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have he : a * ε ≤ δ ^ 2 * (δ/2) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans
      ((le_div_iff₀' (by positivity : 0 < a+1)).mp (min_le_right _ _))
  obtain ⟨d,hd,P,hr,ho⟩ := h ε hε
  let S := fun j => Finset.univ.filter fun i => A i j
  choose Q hsub hle hcost hgood using
    (fun j => Trim.discard hd P (S j) hδ (P j))
  refine ⟨d,hd,Q,?_,?_⟩
  · intro j
    have hsum : (∑ i ∈ S j, overlap (P i) (P j)) ≤ a * ε := by
      refine (Finset.sum_le_sum (s := S j) (fun i hi =>
        (ho i j (Finset.mem_filter.mp hi).2).le)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by unfold a; exact_mod_cast Finset.card_le_univ (S j)) hε.le
    have hl := le_of_mul_le_mul_left ((hcost j).trans (hsum.trans he)) (pow_pos hδ 2)
    have hε' : ε ≤ δ/2 := min_le_left _ _
    obtain ⟨hlow, hhigh⟩ := abs_lt.mp (hr j)
    exact abs_lt.mpr ⟨by linarith only [hlow, hl, hε'], by linarith only [hhigh, hε', hle j, hδ]⟩
  · intro i j hij u
    exact (Trim.contract_right (P i) (Q i) (hsub i) _).trans
      (Trim.scaled (P i) (Q j) hδ (hgood j i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩)) u)

end Networks.Price
