import Networks.HeatExperiment
import Networks.HeatClipTail

/-!
The local interference consists of one unscaled B word and the incoming A
words, each scaled by the square root of the edge power. The same weights
on their clipped covariances yield a nonsingular Gaussian reference after
addition of independent white noise.
-/

noncomputable section

namespace Networks.Heat.Split

open CoreScore Matrix Letters.Channel
open Lupin (physicalXi)
open scoped MatrixOrder

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (i : V)

/-- The clipped covariance of the individual signal entering receiver i. -/
def cap (j : ↥(neighborhood X.E i)) : Matrix (Fin n) (Fin n) ℝ :=
  if j.1 = i then spectralCap (1 / 10) (X.hS i)
  else physicalXi l • spectralCap (1 / 10) (X.hC j.1)

theorem cap_posSemidef (j : ↥(neighborhood X.E i)) : (cap X i j).PosSemidef := by
  unfold cap
  split
  · exact spectralCap_posSemidef (by norm_num) _
  · exact (spectralCap_posSemidef (by norm_num) _).smul X.reg.links.xi_pos.le

theorem sum_cap :
    (∑ j : ↥(neighborhood X.E i), cap X i j) =
      spectralCap (1 / 10) (X.hS i) +
        ∑ j ∈ incoming X.E i, physicalXi l • spectralCap (1 / 10) (X.hC j) := by
  have hi : i ∉ incoming X.E i := fun h => X.hE.loopless i (mem_incoming.mp h)
  let f := fun j : V => if j = i then spectralCap (1 / 10) (X.hS i)
    else physicalXi l • spectralCap (1 / 10) (X.hC j)
  refine (Finset.sum_coe_sort (neighborhood X.E i) f).trans ?_
  rw [neighborhood, Finset.sum_insert hi]
  simp only [f, ↓reduceIte]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj =>
    ite_eq_right (show j ≠ i by rintro rfl; exact hi hj))

/-- The factor 1/m cancels both the m independent white noise contributions
and the additional factor m in the covariance of each split signal. -/
theorem reference_eq {s : ℝ} :
    let m : ℝ := (neighborhood X.E i).card
    (Real.sqrt m)⁻¹ ^ 2 • ∑ j : ↥(neighborhood X.E i),
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (m * s) • cap X i j) =
      1 + s • ∑ j : ↥(neighborhood X.E i), cap X i j := by
  let m : ℝ := (neighborhood X.E i).card
  have hm : 0 < m := by
    unfold m
    exact_mod_cast (Finset.card_pos.mpr (show (neighborhood X.E i).Nonempty from
      ⟨i, Finset.mem_insert_self _ _⟩))
  dsimp only
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_add, smul_smul, smul_smul,
    inv_pow, Real.sq_sqrt hm.le, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_smul, one_mul]

theorem reference_bound {s : ℝ} (hs : 0 < s) :
    let m : ℝ := (neighborhood X.E i).card
    let R := (Real.sqrt m)⁻¹ ^ 2 • ∑ j : ↥(neighborhood X.E i),
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (m * s) • cap X i j)
    R.PosDef ∧ R ≤ (1 + s * (3 / 20)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  dsimp only
  rw [reference_eq X i]
  refine ⟨PosDef.one.add_posSemidef
    ((posSemidef_sum _ fun j _ => cap_posSemidef X i j).smul hs.le), ?_⟩
  have hdeg : ((incoming X.E i).card : ℝ) * physicalXi l ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast X.hE.indegree i) X.reg.links.xi_pos.le).trans
      X.reg.degree_xi
  have hb : (1 : ℝ) * (1 / 10) * (1 + ((incoming X.E i).card : ℝ) * physicalXi l) ≤ 3 / 20 :=
    by linarith only [hdeg]
  have hcap := clippedNoise_cap (incoming X.E i) (C := fun j => spectralCap (1 / 10) (X.hC j))
    X.reg.links.xi_pos.le zero_le_one hs.le hb (spectralCap_le_identity _ (X.hS i))
      (fun j _ => spectralCap_le_identity _ (X.hC j))
  rw [sum_cap, add_smul, one_smul]
  exact add_le_add le_rfl (Matrix.le_iff.mpr (by simpa only [one_mul] using hcap))

/-- Centering each emitting word centers their total interference even for a
dependent finite posterior. -/
theorem L_centered : mean X.q (X.L i) = 0 := by
  ext k
  change mean X.q (X.L i) k = (0 : Space n) k
  have hsum (v : V → Space n) :
      (∑ j ∈ incoming X.E i, v j) k = ∑ j ∈ incoming X.E i, v j k :=
    map_sum (EuclideanSpace.proj k : Space n →L[ℝ] ℝ) v (incoming X.E i)
  simp only [mean_apply, Experiment.L, interferenceWord, PiLp.add_apply, hsum,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← mean_apply, X.B_centered i, PiLp.zero_apply, zero_add, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  change mean X.q (fun ω => Real.sqrt (physicalXi l) • X.A j ω) k = _
  rw [mean_smul, X.A_centered, smul_zero, PiLp.zero_apply]

end Networks.Heat.Split
