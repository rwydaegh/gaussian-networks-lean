import Networks.ExactObs

/-! Total correlation under the coordinate maps used by the physical cuts. -/

noncomputable section

namespace Networks.Exact.Phys

open MeasureTheory ProbabilityTheory InformationTheory Accounting
open scoped ENNReal Classical

section CoordinateMaps

variable {ι E F : Type} [Fintype ι] [MeasurableSpace E] [MeasurableSpace F]
  (μ : Measure (ι → E)) [IsProbabilityMeasure μ]
  {f : ι → E → F}

/-- The product of marginals commutes with coordinatewise processing. -/
theorem product_map_coordinates (hf : ∀ i, Measurable (f i)) :
    (KL.product μ).map (fun x i => f i (x i)) =
      KL.product (μ.map (fun x i => f i (x i))) := by
  let T : (ι → E) → ι → F := fun x i => f i (x i)
  have hT : Measurable T := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hprob (i : ι) : IsProbabilityMeasure (μ.map (Function.eval i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  change (KL.product μ).map T = KL.product (μ.map T)
  unfold KL.product
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  rw [Measure.map_map (hf i) (measurable_pi_apply i), Measure.map_map (measurable_pi_apply i) hT]
  rfl


/-- Restricting to a smaller set can only lower total correlation. -/
theorem boundary_tc_mono {X Y : Set ι} (h : X ⊆ Y) : KL.tc μ X ≤ KL.tc μ Y := by
  let T : (Y → E) → X → E := fun y i => y ⟨i, h i.property⟩
  have hm : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : T ∘ KL.pick Y = (KL.pick X : (ι → E) → _) := rfl
  have hk := klDiv_map_le (μ.map (KL.pick Y)) ((KL.product μ).map (KL.pick Y)) hm
  rwa [Measure.map_map hm (KL.measurable_pick Y), Measure.map_map hm (KL.measurable_pick Y), he]
    at hk

/-- Equality of selected coordinates under a coordinatewise change implies
equality of their total correlations. -/
theorem tc_map_coordinates_eq {f : ι → E → E} (hf : ∀ i, Measurable (f i))
    {X : Set ι} (hX : ∀ i ∈ X, f i = id) :
    KL.tc (μ.map (fun x i => f i (x i))) X = KL.tc μ X := by
  let T : (ι → E) → ι → E := fun x i => f i (x i)
  have hT : Measurable T := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  let : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have he : KL.pick X ∘ T = (KL.pick X : (ι → E) → _) := by
    funext x i
    exact congrFun (hX i i.property) (x i)
  change KL.tc (μ.map T) X = _
  unfold KL.tc
  rw [← product_map_coordinates μ hf, Measure.map_map (KL.measurable_pick X) hT,
    Measure.map_map (KL.measurable_pick X) hT, he]

end CoordinateMaps

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)

private def truncateCoordinate : Obs k k → Label n → Label n
  | .j => fun y => (y.1, y.2.1, 0)
  | _ => id

private theorem measurable_truncateCoordinate (i : Obs k k) :
    Measurable (truncateCoordinate (n := n) i) := by
  cases i <;> try exact measurable_id
  exact measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const)

private theorem truncateCoordinate_eq :
    (fun x i => truncateCoordinate (n := n) i (x i)) = gateTruncate (k := k) (n := n) := by
  funext x i
  cases i <;> rfl

theorem gate_finiteTC (hf : FiniteTC H G g c) :
    klDiv (gateLaw H G g c) (KL.product (gateLaw H G g c)) ≠ ∞ := by
  have hp := product_map_coordinates (law H G g c) (measurable_truncateCoordinate (n := n))
  rw [truncateCoordinate_eq, ← gateLaw_eq_map H G g c] at hp
  have h := klDiv_map_le (law H G g c) (KL.product (law H G g c))
    (measurable_gateTruncate (n := n) (k := k))
  rw [← gateLaw_eq_map H G g c, hp] at h
  exact ne_top_of_le_ne_top hf h

theorem gate_tc_eq_of_omitsJ {X : Set (Obs k k)} (hX : Obs.j ∉ X) :
    KL.tc (gateLaw H G g c) X = KL.tc (law H G g c) X := by
  have h := tc_map_coordinates_eq (law H G g c) (measurable_truncateCoordinate (n := n))
    (X := X) (by
      intro i hi
      cases i <;> try rfl
      exact (hX hi).elim)
  rwa [truncateCoordinate_eq, ← gateLaw_eq_map H G g c] at h

theorem gateProject_eq_of_omitsJ {X : Set (Obs k k)} (hX : Obs.j ∉ X) :
    gateProject H G g c X = project H G g c X := by
  funext w i
  rcases i with ⟨i, hi⟩
  cases i <;> try rfl
  exact (hX hi).elim

end Networks.Exact.Phys
