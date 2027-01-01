import Networks.PriceGapPower

/-! Charge each interfering first input to its incoming edge, and the
second input of the same pair to one additional term. -/

noncomputable section

namespace Networks.PriceGap

open GapCore Lupin

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]
  {D : ℕ} {l : CoreScore.Links} {p : DraftPower}

private theorem sq_gain_le {g a : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ((g * a : ℚ) : ℝ) ^ 2 ≤ (g : ℝ)^2 := by
  rw [Rat.cast_mul, mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  have hlo : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hhi : (a : ℝ) ≤ 1 := by exact_mod_cast ha'
  simpa using (sq_le_sq₀ hlo zero_le_one).mpr hhi

theorem interference_le (E : EdgeSet J S) (hE : Heat.Bounded D E)
    (he : l.edge ≤ 1) (ha : p.first ≤ 1) (hb : p.second ≤ 1) (i : Users J S) :
    (∑ j ∈ Finset.univ.filter (fun j : Users J S =>
      j ≠ i ∧ (i.2 = false ∨ j.2 = true)),
      ((channel E (links l p)).gain i j : ℝ)^2) ≤ ((D : ℝ) + 1) * physicalT l := by
  let t := physicalT l
  let charge : Users J S → ℝ := fun j =>
    if j.2 then (if j.1 = i.1 then t else 0)
    else (if (j.1, i.1) ∈ E then t else 0)
  have ht : 0 ≤ t := sq_nonneg _
  have h0 (j : Users J S) : 0 ≤ charge j := by
    unfold charge
    split_ifs <;> first | exact ht | exact le_rfl
  have hgate : ((l.weak * p.second : ℚ) : ℝ)^2 ≤ t := sq_gain_le p.second_pos.le hb
  have hedge : ((l.weak * l.edge * p.first : ℚ) : ℝ)^2 ≤ t :=
    (sq_gain_le p.first_pos.le ha).trans (sq_gain_le l.edge_pos.le he)
  rw [Finset.sum_filter]
  refine le_trans (b := ∑ j, charge j) (Finset.sum_le_sum ?_) ?_
  · intro j _
    split_ifs with h
    · rcases i with ⟨v, _ | _⟩ <;> rcases j with ⟨w, _ | _⟩
      · have hvw : v ≠ w := by rintro rfl; exact h.1 rfl
        simp only [channel, ScalarIC.unit, gain, links, hvw, charge, Bool.false_eq_true,
          ↓reduceIte]
        split
        · exact hedge
        · simp
      · by_cases hvw : v = w
        · subst w
          simpa [channel, ScalarIC.unit, gain, links, charge] using hgate
        · simp [channel, ScalarIC.unit, gain, links, hvw, Ne.symm hvw, charge]
      · simp at h
      · have hvw : v ≠ w := by rintro rfl; exact h.1 rfl
        simp [channel, ScalarIC.unit, gain, links, hvw, Ne.symm hvw, charge]
    · exact h0 j
  · unfold Users
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, charge, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Heat.incoming E i.1).card : ℝ) ≤ D := by exact_mod_cast hE.indegree i.1
    change t + ((Heat.incoming E i.1).card : ℝ) * t ≤ ((D : ℝ) + 1) * t
    linarith only [mul_le_mul_of_nonneg_right hcard ht]

theorem cutMargins_of_radius (E : EdgeSet J S) (hE : Heat.Bounded D E)
    {T : ℝ} (hl : DraftLinkWindow l) (hp : DraftPriceWindow l p (slotRank S false) T)
    (he : l.edge ≤ 1) (ha : p.first ≤ 1) (hb : p.second ≤ 1)
    (hm : ∀ (b : Bool) (g I : ℝ), |g ^ 2 / slotRank S b - T| ≤ physicalT l →
        0 ≤ I → I ≤ ((D : ℝ) + 1) * physicalT l →
        CoreScore.isolatedRate g (slotRank S b) <
          Real.log (1 + g ^ 2 / (1 + I)) / 2) :
    CutMargins E (links l p) := by
  intro i
  have hd : (channel E (links l p)).gain i i = directGain (links l p) i.2 := by
    rcases i with ⟨i, _ | _⟩ <;> simp [channel, ScalarIC.unit, gain, directGain]
  rw [hd]
  exact (hm i.2 _ _ (active_bound hl hp i.2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (interference_le E hE he ha hb i)).le

end Networks.PriceGap
