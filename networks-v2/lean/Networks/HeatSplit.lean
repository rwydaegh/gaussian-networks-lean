import Networks.HeatSplitIncoming
import Networks.HeatSplitReduce
import Networks.HeatSplitBudget

/-! The two scalar weak-observation inequalities pay for all the
components of the observed interference. The local dependence charge
stays outside the factor s. -/

noncomputable section

namespace Networks.Heat

open CoreScore Lupin Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) {C : ℝ}

namespace Split

theorem cost_bound (hB : X.FaintB C) (i : V)
    {s : ℝ} (hs : 0 < s) (hms : shares X i * s ≤ 1 / 6) (j : Ind X i) :
    (cost X i s j ≤ C * ((shares X i * s) *
      (X.d j.1 + X.w j.1 + (shares X i * s) * X.e j.1 + X.D i))) ∨
    (cost X i s j ≤ 4 * ((shares X i * s * physicalXi l) * (X.e j.1 + X.w j.1))) := by
  have hm := mul_pos (shares_pos X i) hs
  by_cases h : j.1 = i
  · left
    simp only [cost,ref,cap,signal,h,↓reduceIte]
    exact hB i _ hm hms
  · right
    simp only [cost,ref,cap,signal,h,↓reduceIte,smul_smul]
    exact X.faintA j.1 _ (mul_pos hm X.reg.links.xi_pos)
      ((mul_le_of_le_one_right hm.le (X.reg.xi_eps.trans X.reg.eps_one)).trans (hms.trans (by norm_num)))

end Split

open Split

/-- The faint B estimate controls the actual sum of interfering words,
uniformly over all graphs with this degree bound and all dimensions. -/
theorem Experiment.faint_of_faintB (hC : 0 ≤ C) (hB : X.FaintB C) :
    X.Faint (faintCost Δ C) := by
  intro i s hs hs'
  have hms := shares_mul_le X i hs hs'
  have hd (j : V) : 0 ≤ X.d j :=
    mixture_densityKL_nonneg X.hq (fun ω => X.A j ω + X.B j ω)
      ((PosDef.one.add_posSemidef (X.hC j)).add_posSemidef (X.hS j))
  have he (j : V) : 0 ≤ X.e j :=
    mixture_densityKL_nonneg X.hq (X.A j) (PosDef.one.add_posSemidef (X.hC j))
  have hw (j : V) : 0 ≤ X.w j := spectralExcess_nonneg _ _
  have hb := budget (ι := Ind X i) (Δ := Δ) hC hs X.reg.links.xi_pos.le
    (X.reg.xi_eps.trans X.reg.eps_one) (X.D_nonneg i) (shares_le X i) hms
    (fun j => X.d j.1) (fun j => X.e j.1) (fun j => X.w j.1)
    (cost X i s) (fun j => hd j.1) (fun j => he j.1) (fun j => hw j.1)
    (cost_bound X hB i hs hms)
  have heq : (∑ j : Ind X i, (X.d j.1 + X.w j.1 + (s + physicalXi l) * X.e j.1)) =
      ∑ j ∈ neighborhood X.E i, (X.d j + X.w j + (s + physicalXi l) * X.e j) :=
    Finset.sum_coe_sort _ (fun j => X.d j + X.w j + (s + physicalXi l) * X.e j)
  rw [← heq]
  exact (reduction X i hs).trans hb

end Networks.Heat
