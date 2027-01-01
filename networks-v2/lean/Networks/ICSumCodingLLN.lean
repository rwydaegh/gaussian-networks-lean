import Networks.CoreModel
import Networks.EnumLLN

/-! Independent repetitions of a scalar interference code. We count a
block as incorrect if any receiver makes an error on that block. -/
noncomputable section

namespace Networks.ICSumCoding

open Letters Letters.Channel Letters.Operational MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {n B : ℕ}

open scoped Classical in
def bad (H : ScalarIC ι) (u : ι → User n) (t : ℝ) (w : Fin B → ScalarIC.Messages u) :
    Set (Fin B → ι → Space n) :=
  {z | (∃ i, (B : ℝ) * (n : ℝ) * (H.power i : ℝ) < ∑ b, ‖(u i).X (w b i)‖ ^ 2) ∨
    t * (B : ℝ) < ((Finset.univ.filter fun b =>
      ∃ i, (u i).decode (H.received u i (w b, z b)) ≠ w b i).card : ℝ)}

def badProb (H : ScalarIC ι) (u : ι → User n) (t : ℝ) (w : Fin B → ScalarIC.Messages u) : ℝ :=
  (Measure.pi (fun _ : Fin B => Measure.pi (fun _ : ι => stdGaussian (Space n)))).real
    (bad H u t w)

private def failure (H : ScalarIC ι) (u : ι → User n) : Set (ScalarIC.Sample u) :=
  {x | ∃ i, (u i).decode (H.received u i x) ≠ x.1 i}

private theorem measurable_failure (H : ScalarIC ι) (u : ι → User n) :
    MeasurableSet (failure H u) := by
  unfold failure
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun
    ((u i).measurable_decode.comp (H.measurable_received u i))
    ((measurable_pi_apply i).comp measurable_fst)).compl

/-- The extra coordinate counts joint errors. -/
private def cost (H : ScalarIC ι) (u : ι → User n) : Option ι → ScalarIC.Sample u → ℝ
  | none => (failure H u).indicator (fun _ => 1)
  | some i => fun x => ‖(u i).X (x.1 i)‖ ^ 2

private def limit (H : ScalarIC ι) (n : ℕ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => n * (H.power i : ℝ)

private theorem measurable_cost (H : ScalarIC ι) (u : ι → User n) :
    ∀ i, Measurable (cost H u i)
  | none => measurable_const.indicator (measurable_failure H u)
  | some i => (measurable_of_finite
      (fun w : ScalarIC.Messages u => ‖(u i).X (w i)‖ ^ 2)).comp measurable_fst

private theorem integrable_cost (H : ScalarIC ι) (u : ι → User n) :
    ∀ i, Integrable (cost H u i) (ScalarIC.law u)
  | none => (integrable_const _).indicator (measurable_failure H u)
  | some i => by
    let f := fun w : ScalarIC.Messages u => ‖(u i).X (w i)‖ ^ 2
    have hf : Integrable f (ScalarIC.messages u) := Integrable.of_finite
    exact hf.comp_fst (Measure.pi (fun _ : ι => stdGaussian (Space n)))

private theorem mean_cost (H : ScalarIC ι) (u : ι → User n) {t : ℝ}
    (he : H.jointError u < t)
    (hp : ∀ i, (∫ w, ‖(u i).X (w i)‖ ^ 2 ∂ScalarIC.messages u) < n * (H.power i : ℝ)) :
    ∀ i, (∫ x, cost H u i x ∂ScalarIC.law u) < limit H n t i := by
  rintro (_ | i)
  · rw [cost, integral_indicator_const (1 : ℝ) (measurable_failure H u), smul_eq_mul, mul_one]
    exact he
  · rw [cost, ScalarIC.law, integral_fun_fst
      (fun w : ScalarIC.Messages u => ‖(u i).X (w i)‖ ^ 2), probReal_univ, one_smul]
    exact hp i

private theorem bad_eq (H : ScalarIC ι) (u : ι → User n) (t : ℝ)
    (w : Fin B → ScalarIC.Messages u) :
    {z : Fin B → ι → Space n |
      ∃ i, limit H n t i * (B : ℝ) < ∑ b, cost H u i (w b, z b)} = bad H u t w := by
  classical
  ext z
  have count : (∑ b, cost H u none (w b, z b)) =
      ((Finset.univ.filter fun b => ∃ i, (u i).decode (H.received u i (w b, z b)) ≠
        w b i).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · exact Set.indicator_of_mem (show (w b, z b) ∈ failure H u from h) (fun _ => (1 : ℝ))
    · exact Set.indicator_of_notMem (show (w b, z b) ∉ failure H u from h) (fun _ => (1 : ℝ))
  simp only [Set.mem_ofPred_eq, bad]
  constructor
  · rintro ⟨_ | i, hi⟩
    · exact Or.inr (count ▸ hi)
    · left
      refine ⟨i, ?_⟩
      rw [mul_assoc, mul_comm (B : ℝ)]
      exact hi
  · rintro (⟨i, hi⟩ | he)
    · refine ⟨some i, ?_⟩
      rw [mul_assoc, mul_comm (B : ℝ)] at hi
      exact hi
    · exact ⟨none, count.symm ▸ he⟩

/-- Strict slack in each mean energy and in the joint error threshold makes
the average conditional probability of an exceptional repetition vanish. -/
theorem bad_tendsto [DecidableEq ι] (H : ScalarIC ι) (u : ι → User n) {t : ℝ}
    (he : H.jointError u < t)
    (hp : ∀ i, (∫ w, ‖(u i).X (w i)‖ ^ 2 ∂ScalarIC.messages u) < n * (H.power i : ℝ)) :
    Tendsto (fun B : ℕ => (∑ w : Fin B → ScalarIC.Messages u, badProb H u t w) /
      (Fintype.card (Fin B → ScalarIC.Messages u) : ℝ)) atTop (𝓝 0) := by
  let ν := Measure.pi (fun _ : ι => stdGaussian (Space n))
  have hlaw : (Fano.uniform (ScalarIC.Messages u)).prod ν = ScalarIC.law u := by
    exact congrArg (fun μ => μ.prod ν) (uniform_pi_finite (fun i => (u i).M))
  have hi := integrable_cost H u
  have hm := mean_cost H u he hp
  rw [← hlaw] at hi hm
  have ht := EnumLLN.upper (ν := ν) (measurable_cost H u) hi hm
  refine ht.congr' (Eventually.of_forall fun B => ?_)
  refine congrArg (fun x : ℝ => x / (Fintype.card (Fin B → ScalarIC.Messages u) : ℝ))
    (Finset.sum_congr rfl fun w _ => ?_)
  exact congrArg (Measure.pi (fun _ : Fin B => ν)).real (bad_eq H u t w)

end Networks.ICSumCoding
