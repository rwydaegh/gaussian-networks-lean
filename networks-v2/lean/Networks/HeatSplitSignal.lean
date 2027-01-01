import Networks.HeatExperiment

/-! Scale one local B word and the incoming A words so that the
normalized sum has exactly the physical signal of the weak observation. -/

noncomputable section

namespace Networks.Heat.Split

open CoreScore Lupin Letters.Channel

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (i : V)

abbrev Ind := ↥(neighborhood X.E i)

def shares : ℝ := Fintype.card (Ind X i)

theorem shares_eq : shares X i = (neighborhood X.E i).card := by
  simp [shares,Ind]

theorem card_pos : 0 < Fintype.card (Ind X i) :=
  Fintype.card_pos_iff.mpr ⟨⟨i,Finset.mem_insert_self _ _⟩⟩

theorem shares_pos : 0 < shares X i := Nat.cast_pos.mpr (card_pos X i)

theorem shares_le : shares X i ≤ (Δ : ℝ) + 1 := by
  rw [shares_eq]
  have hi : i ∉ incoming X.E i := fun h => X.hE.loopless i (mem_incoming.mp h)
  rw [neighborhood,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (by exact_mod_cast X.hE.indegree i) _

theorem shares_mul_le {s : ℝ} (hs : 0 < s) (h : s ≤ 1 / (6 * ((Δ : ℝ) + 1))) :
    shares X i * s ≤ 1 / 6 := by
  have h' := (le_div_iff₀ (by positivity : 0 < 6 * ((Δ : ℝ) + 1))).mp h
  linarith only [h',mul_le_mul_of_nonneg_right (shares_le X i) hs.le]

def signal (s : ℝ) (ω : X.Atom) (j : Ind X i) : Space n :=
  if j.1 = i then Real.sqrt (shares X i * s) • X.B j.1 ω
  else Real.sqrt (shares X i * s * physicalXi l) • X.A j.1 ω

theorem signal_mean {s : ℝ} (hs : 0 < s) :
    (fun ω => (Real.sqrt (shares X i))⁻¹ • ∑ j, signal X i s ω j) =
      fun ω => Real.sqrt s • X.L i ω := by
  funext ω
  have hm := shares_pos X i
  have hi : i ∉ incoming X.E i := fun h => X.hE.loopless i (mem_incoming.mp h)
  let f := fun j : V => if j = i then Real.sqrt (shares X i * s) • X.B j ω
      else Real.sqrt (shares X i * s * physicalXi l) • X.A j ω
  have hf : (∑ j, signal X i s ω j) =
      Real.sqrt (shares X i * s) • X.B i ω +
      ∑ j ∈ incoming X.E i, Real.sqrt (shares X i * s * physicalXi l) • X.A j ω := by
    refine (Finset.sum_coe_sort (neighborhood X.E i) f).trans ?_
    rw [neighborhood, Finset.sum_insert hi]
    simp only [f, ↓reduceIte]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
      ite_eq_right (show j ≠ i by rintro rfl; exact hi hj))
  rw [hf, Experiment.L, interferenceWord, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  have hm' := (Real.sqrt_pos.mpr hm).ne'
  simp only [smul_smul,Real.sqrt_mul (mul_pos hm hs).le,Real.sqrt_mul hm.le,
    ← mul_assoc,inv_mul_cancel₀ hm',one_mul]

end Networks.Heat.Split

