import Networks.HeatReplacePair
import Networks.HeatReplaceFirst
import Networks.HeatReplaceInformation

/-! The two physical Gaussian transports with a single displacement
budget. The Gaussian attached by the second transport is independent of
the A label, including when that label has repeated emitted values. -/

noncomputable section

namespace Networks.HeatReplace

open MeasureTheory ProbabilityTheory InformationTheory Matrix Letters.Channel
open Heat HeatFlow LupinDiscrete Heat.Resample CoreScore Lupin
open Capacity.NoiseComparison (densityMeasure)
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V] {n Δ : ℕ} {ε T : ℝ} {l : Links}
    (X : Experiment V n Δ ε l T)

theorem exists_pair (i : V) {C : ℝ} (hC : 0 ≤ C) (hf : X.Faint C) : Nonempty (Pair X i C) := by
  obtain ⟨ν,hν,hfresh,hG,hd,hcost⟩ := X.first_replacement_coupling hC hf i
  let μ := wordNoiseLaw X.q (X.rest i) ν
  let : IsProbabilityMeasure μ := probability_wordNoiseLaw X.q (X.rest i) ν X.hq
  let obs : FirstSpace X → Alphabet X.S (i,false) := fun z => z.1 (i,false)
  let g : FirstSpace X → Space n := fun z => z.2.2
  have hj : Measurable obs := (measurable_pi_apply _).comp measurable_fst
  have hx : Measurable g := measurable_snd.comp measurable_snd
  obtain ⟨hR,hR',_⟩ := padding_bounds X i (u := 0) le_rfl
  have hinfo : klDiv (μ.map (fun w => (obs w, g w))) ((μ.map obs).prod (μ.map g)) ≤
      ENNReal.ofReal (X.D i) := X.local_A_wordNoise_information_le i ν measurable_snd
  obtain ⟨η,hη,hleft,hprod,hgi,hgc⟩ := conditional_transport_real μ hj hx hR
    (split_variance_bounds X.reg).1.le hR' (X.D_nonneg i) hG hinfo
  exact ⟨ν,hν,η,hη,hleft,hfresh,hG,extension_label_noise X i ν η hfresh hprod,hd,hcost,hgi,hgc⟩

namespace Pair

variable {X} {i : V} {C : ℝ} (P : Pair X i C)

def padded (u : ℝ) : Measure (Space n × Space n) :=
  let a := physicalT l / ε
  let M := replacementNoise (physicalR l) (physicalT l) (X.Z i) u
  paddedCoupling P.η (fun z => X.A i z.1.1 + weakDraw X i z.1) (fun z => X.A i z.1.1 + z.2)
    ((4 * a) • M - smallCov X i) ((1 - 4 * a) • M)

theorem paddedMarginals {u : ℝ} (hu : 0 ≤ u) :
    (P.padded u).map Prod.fst = densityMeasure (mixtureDensity X.q
      (fun ω => X.A i ω + Real.sqrt (physicalT l) • X.L i ω) ((physicalR l + u) • 1)) ∧
    (P.padded u).map Prod.snd = densityMeasure (mixtureDensity X.q (X.A i)
      (replacementNoise (physicalR l) (physicalT l) (X.Z i) u)) ∧
    (∫ y, ‖y.1 - y.2‖ ^ 2 ∂P.padded u) ≤ (24 * C + 8) * (ε * X.Fstar i) := by
  have h := paddedCoupling_physical X i hu P.η
    (atom := fun z => z.1.1) (z := fun z => z.1.2.1) (gp := Prod.snd)
    (by fun_prop) (by fun_prop) measurable_snd P.atom_noise P.reference
  exact ⟨h.1,h.2.1,h.2.2.le.trans P.modifiedCost.2⟩

end Pair
end Networks.HeatReplace
