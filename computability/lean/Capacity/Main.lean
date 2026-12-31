import Capacity.Assembly
import Capacity.Converse
import Capacity.GaussianLower

/-! The two remaining inputs separate the sparse game construction from
the finite Gaussian-mixture estimate. The projection perturbation, choice
of scale, coding theorems, and reduction are applied below. -/
noncomputable section
namespace Capacity
open Nat.Partrec (Code)
open scoped Matrix.Norms.L2Operator

/-- Only the sparse projection instance and its effective encoding.
There is no capacity or entropy in this hypothesis. -/
def SparseGameInput : Prop :=
  ∃ (l : ℕ) (g : Code → Data l) (Δ : ℚ) (levels : ∀ d : ℕ, Fin d → Fin l)
      (bVals rVals : Finset ℚ) (w : ℕ), SparseGames l g Δ levels bVals rVals w

def AnalyticInput : Prop := ∃ C δ : ℝ, 0 < δ ∧ FiniteConverse C δ

theorem paper_of_sparse_games_and_converse (games : SparseGameInput)
    (converse : AnalyticInput) : PaperClaim := by
  obtain ⟨l,g,Δ,levels,b,r,w,h⟩ := games
  obtain ⟨C,δ,hδ,analytic⟩ := converse
  let M := max (Uniform.bound l b r w) (max 22 C)
  let d := min (Uniform.radius l b r w) (min (1/10) δ)
  have h22 : 22 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM : 0 ≤ M := le_trans (by norm_num) h22
  have hd : 0 < d := lt_min (Uniform.radius_pos _ _ _ _) (lt_min (by norm_num) hδ)
  apply paper_of_estimates (h.build hM hd (le_max_left _ _) (min_le_left _ _))
  intro s hs hsd hs1 c
  have h1 : s ≤ 1 := by exact_mod_cast hs1
  obtain ⟨hr,hs10,hsδ⟩ := (lt_min_iff.mp hsd).imp_right lt_min_iff.mp
  have hb := h.sparse c
  have hf := hb.norm_F_le_one hs.le h1 hr.le
  have hF := hb.F_bounds s hf
  have hD := hb.D_bounds h.dim
  refine ⟨finite_upper analytic h.dim (g c) s (Promise.xi l) hs hsδ hs1
    (fun k => (hD k).2) hF hM (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro k hk P hp
  have hs' : s ≤ 1/10 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact hs10.le
  have h0 : (0:ℝ) ≤ s := by exact_mod_cast hs.le
  apply le_trans _ (GaussianLower.entropy_lower h.dim (g c) s (Promise.xi l)
    hs.le hs' (fun k => ⟨(hD k).1, le_trans (hD k).2.2 (by norm_num)⟩) hF k hk P hp)
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h22 (pow_nonneg h0 15)) _)
    (by positivity)) _

end Capacity
