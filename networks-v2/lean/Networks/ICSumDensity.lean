import Networks.ICSumDensityTable
import Networks.ICSumDensityPower

/-!
Density for independent senders. We use the original messages and noises for
both experiments. The table decoder agrees with the old decoder outside a small
exceptional set even after the received signal changes. No change of block
length or estimate of total variation is needed.
-/
noncomputable section

namespace Networks.ICSum

open Letters Letters.Channel Letters.Operational Set Filter MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem choose_decoder (H : ScalarIC ι) (u : ι → User n) (i : ι)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (l : List (Fin n × ℚ)) (f : List Bool → (u i).M) (U B : Set (Space n)),
      U ∈ 𝓝 0 ∧ (ScalarIC.law u).real (H.received u i ⁻¹' B) ≤ δ ∧
      ∀ x ∉ B, ∀ a ∈ U, f (record l (x + a)) = (u i).decode x := by
  let μ := (ScalarIC.law u).map (H.received u i)
  have hm := H.measurable_received u i
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨l,f,U,B,hU,hB,hμ,hf⟩ := robust_decoder (u i) μ hδ
  rw [show μ = _ from rfl, map_measureReal_apply hm hB] at hμ
  exact ⟨l,f,U,B,hU,hμ,hf⟩

/-- Rational finite tables have the same finite alphabets and arbitrarily
small extra joint error. Their expected energy inequalities are strict. -/
theorem density (H : ScalarIC ι) (u : ι → User n) (hn : 0 < n)
    (hpow : ∀ i, H.power i = 1)
    (hp : H.average (ScalarIC.messages u) (fun j => (u j).X)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ι → User n, (∀ i, IsTable (v i)) ∧
      (∀ i, Fintype.card (v i).M = Fintype.card (u i).M) ∧
      (∀ i, (∫ m, ‖(v i).X m‖ ^ 2 ∂Fano.uniform (v i).M) < n) ∧
      H.jointError v ≤ H.jointError u + ε := by
  classical
  let δ := ε / (Fintype.card ι + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose l f U B hU hB hf using fun i => choose_decoder H u i hδ
  obtain ⟨Y,hq,he,hd⟩ := perturb_encoders u H hn hpow hp U hU
  let v (i : ι) : User n := { u i with
    X := Y i
    decode := fun x => f i (record (l i) x)
    measurable_decode := measurable_lookup (l i) (f i) }
  refine ⟨v,fun i => ⟨hq i,l i,f i,fun _ => rfl⟩,fun _ => rfl,he,?_⟩
  let R (i : ι) := H.received u i ⁻¹' B i
  have hR : (ScalarIC.law u).real (⋃ i, R i) ≤ ε := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (s := Finset.univ) (fun i _ => hB i)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    refine (mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
      (Fintype.card ι : ℝ) + 1 by linarith) hδ.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  let A := {w : ScalarIC.Sample u | ∃ i, (u i).decode (H.received u i w) ≠ w.1 i}
  let A' := {w : ScalarIC.Sample v | ∃ i, (v i).decode (H.received v i w) ≠ w.1 i}
  have sub : A' ⊆ A ∪ ⋃ i, R i := by
    rintro w ⟨i,hi⟩
    by_cases hw : H.received u i w ∈ B i
    · exact Or.inr (mem_iUnion.mpr ⟨i,hw⟩)
    left
    refine ⟨i,?_⟩
    let a := H.signal (fun j => Y j (w.1 j)) i -
      H.signal (fun j => (u j).X (w.1 j)) i
    have hsum : H.received u i w + a = H.received v i w := by
      change H.signal (fun j => (u j).X (w.1 j)) i + w.2 i + a =
        H.signal (fun j => Y j (w.1 j)) i + w.2 i
      unfold a
      abel
    have hf' := hf i _ hw a (hd w.1 i)
    rw [hsum] at hf'
    intro hh
    exact hi (hf'.trans hh)
  exact (measureReal_mono (μ := ScalarIC.law u) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hR))

end Networks.ICSum
