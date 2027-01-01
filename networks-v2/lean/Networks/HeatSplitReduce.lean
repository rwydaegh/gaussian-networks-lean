import Networks.HeatSplitDPI
import Networks.HeatSplitSignal
import Networks.HeatSplitCov
import Networks.HeatSplitLocal
import Networks.HeatFaintReferenceKL

/-! The divergence of the physical interference is bounded by the local
total correlation and a sum of scalar-share divergences. -/

noncomputable section

namespace Networks.Heat.Split

open CoreScore Lupin Letters.Channel Matrix
open scoped ENNReal MatrixOrder

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T) (i : V)

theorem signal_tc (s : ℝ) :
    ScalarIC.totalCorrelation ((LupinDiscrete.law X.q).map (signal X i s)) ≤
      ENNReal.ofReal (X.D i) := by
  let b := fun j : Ind X i => if j.1 = i then true else false
  let a := fun j : Ind X i => if j.1 = i then Real.sqrt (shares X i * s)
    else Real.sqrt (shares X i * s * physicalXi l)
  have he : signal X i s =
      fun ω (j : Ind X i) => a j • X.emit (j.1, b j) (ω (j.1, b j)) := by
    funext ω j
    let pick (v : V) (b : Bool) := X.emit (v,b) (ω (v,b))
    change signal X i s ω j = a j • pick j.1 (b j)
    by_cases h : j.1 = i <;> simp only [signal,a,b,h,↓reduceIte] <;> rfl
  rw [he]
  exact local_tc X i b a

def ref (s : ℝ) (j : Ind X i) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (shares X i * s) • cap X i j

theorem ref_pd {s : ℝ} (hs : 0 < s) (j : Ind X i) : (ref X i s j).PosDef :=
  PosDef.one.add_posSemidef ((cap_posSemidef X i j).smul (mul_pos (shares_pos X i) hs).le)

def cost (s : ℝ) (j : Ind X i) : ℝ :=
  densityKL (mixtureDensity X.q (fun ω => signal X i s ω j) 1)
    (gaussianDensity (ref X i s j))

set_option maxRecDepth 3000 in
theorem reduction {s : ℝ} (hs : 0 < s) :
    densityKL (mixtureDensity X.q (fun ω => Real.sqrt s • X.L i ω) 1)
      (gaussianDensity (1 + s • X.Z i)) ≤
      X.D i + ∑ j, cost X i s j := by
  let R := (Real.sqrt (shares X i))⁻¹ ^ 2 • ∑ j, ref X i s j
  have hr : R.PosDef ∧ R ≤ (1 + s * (3 / 20)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    unfold R ref
    rw [shares_eq]
    exact reference_bound X i hs
  have h := sum_dpi (card_pos X i) X.hq (signal X i s) (ref X i s)
    (ref_pd X i hs) hr.1 (X.D_nonneg i) (signal_tc X i s)
  change densityKL (mixtureDensity X.q
    (fun ω => (Real.sqrt (shares X i))⁻¹ • ∑ j, signal X i s ω j) 1)
    (gaussianDensity R) ≤ X.D i + ∑ j, cost X i s j at h
  rw [signal_mean X i hs] at h
  apply le_trans _ h
  exact heatFaintReference_densityKL_min (p := X.q) (X.L i) X.hq.1 X.hq.2
    (L_centered X i) hs.le (by norm_num : (0 : ℝ) ≤ 3 / 20) hr.1 hr.2

end Networks.Heat.Split
