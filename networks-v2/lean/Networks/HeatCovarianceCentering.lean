import Networks.HeatCovariance
import Networks.HeatInterface

/-! Subtracting the marginal means changes each observation by a translation
and therefore preserves the four entropies of the physical comparison. -/

noncomputable section

open scoped BigOperators
open MeasureTheory Letters.Channel Networks.CoreScore.LupinNormalization

namespace Networks.Heat

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem noiseEntropy_sub_const (μ : Measure Ω) (X : Ω → Space n) (c : Space n) (s : ℝ) :
    noiseEntropy μ (fun ω => X ω - c) s = noiseEntropy μ X s := by
  have ht (y : Space n) (ω : Ω) : s⁻¹ • y - s⁻¹ • (X ω - c) =
      s⁻¹ • (y + c) - s⁻¹ • X ω := by
    rw [smul_sub, smul_add]
    abel
  have hd (y : Space n) : noiseDensity μ (fun ω => X ω - c) s y = noiseDensity μ X s (y + c) := by
    simp only [noiseDensity, Letters.Smoothed.density, ht]
  unfold noiseEntropy
  simp_rw [hd]
  exact integral_add_right_eq_self (fun y => noiseDensity μ X s y * -Real.log (noiseDensity μ X s y)) c

open CoreScore Lupin

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem draftSignal_sub (E : Finset (V × V)) (l : Links)
    (w c : V × Bool → Space n) (i : V × Bool) :
    draftSignal (incoming E) l (w - c) i =
      draftSignal (incoming E) l w i - draftSignal (incoming E) l c i := by
  simp only [draftSignal, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

private theorem draftInterference_sub (E : Finset (V × V)) (l : Links)
    (w c : V × Bool → Space n) (i : V × Bool) :
    draftInterference (incoming E) l (w - c) i =
      draftInterference (incoming E) l w i - draftInterference (incoming E) l c i := by
  simp only [draftInterference, draftSignal_sub, Pi.sub_apply, smul_sub]
  abel

variable [Fintype Ω]

/-- Every physical output entropy and its noise-and-interference entropy are
invariant when the means of that posterior's physical words are subtracted. -/
theorem physicalEntropies_center (E : Finset (V × V)) (l : Links)
    (μ : Measure Ω) (p : Ω → ℝ) (w : Ω → V × Bool → Space n) (i : V × Bool) :
    let wc := fun ω j => center p (fun z => w z j) ω
    let s := (draftNoiseScale l i : ℝ)
    (noiseEntropy μ (fun ω => draftSignal (incoming E) l (wc ω) i) s =
      noiseEntropy μ (fun ω => draftSignal (incoming E) l (w ω) i) s) ∧
    (noiseEntropy μ (fun ω => draftInterference (incoming E) l (wc ω) i) s =
      noiseEntropy μ (fun ω => draftInterference (incoming E) l (w ω) i) s) := by
  let m := fun j => mean p (fun ω => w ω j)
  change
    (noiseEntropy μ (fun ω => draftSignal (incoming E) l (w ω - m) i) _ = _) ∧
    (noiseEntropy μ (fun ω => draftInterference (incoming E) l (w ω - m) i) _ = _)
  simp only [draftSignal_sub, draftInterference_sub, noiseEntropy_sub_const, and_self]

end Networks.Heat
