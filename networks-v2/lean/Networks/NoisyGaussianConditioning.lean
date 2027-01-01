import Letters.ScoreTest

/-! Removal of a known shift and independent side information from KL-based
conditional mutual information. -/

noncomputable section

namespace Networks.NoisyGaussian

open MeasureTheory ProbabilityTheory InformationTheory
open Letters.ScoreTest (info info_chain conditionalInfo conditionalInfo_comm)
open scoped ENNReal

set_option maxHeartbeats 600000

private theorem kl_transport {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P Q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : A → B} {g : B → A} (hf : Measurable f) (hg : Measurable g)
    (hgf : Function.LeftInverse g f) : klDiv (P.map f) (Q.map f) = klDiv P Q := by
  refine le_antisymm (klDiv_map_le P Q hf) ?_
  have h := klDiv_map_le (P.map f) (Q.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf.id, Measure.map_id, Measure.map_id] at h

variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Ω → A} {T : Ω → B} {W : Ω → C}

section Shift

variable [StandardBorelSpace B] [Nonempty B]
variable {F G : A × C → A}

/-- A measurable invertible transformation of the first observation, with
    an inverse that uses the same side information, preserves conditional MI. -/
theorem conditionalInfo_recode_left (hS : Measurable S) (hT : Measurable T)
    (hW : Measurable W) (hF : Measurable F) (hG : Measurable G)
    (hGF : ∀ a c, G (F (a, c), c) = a) :
    conditionalInfo μ (fun ω => F (S ω, W ω)) T W = conditionalInfo μ S T W := by
  let f : (A × C) × B → (A × C) × B := fun p => ((F p.1, p.1.2), p.2)
  let g : (A × C) × B → (A × C) × B := fun p => ((G p.1, p.1.2), p.2)
  let L : A × C → A × C := fun p => (F p, p.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hL : Measurable L := hF.prodMk measurable_snd
  have hi : Function.LeftInverse g f := by intro p; simp [f, g, hGF]
  let K : Kernel (A × C) B := (condDistrib T W μ).comap Prod.snd measurable_snd
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  let M := μ.map fun ω => (S ω, W ω)
  let J := μ.map fun ω => ((S ω, W ω), T ω)
  have hm : M.map L = μ.map fun ω => (F (S ω, W ω), W ω) := by
    change (μ.map fun ω => (S ω, W ω)).map L = _
    rw [Measure.map_map hL (hS.prodMk hW)]
    rfl
  have hr : (M ⊗ₘ K).map f = (M.map L) ⊗ₘ K := by
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    have hφf : Measurable (fun p => φ (f p)) := hφ.comp hf
    have hφk : Measurable (fun p => ∫⁻ y, φ (p, y) ∂K p) :=
      hφ.lintegral_kernel_prod_right'
    rw [lintegral_map hφ hf, Measure.lintegral_compProd hφf,
      Measure.lintegral_compProd hφ, lintegral_map hφk hL]
    rfl
  have hj : J.map f = μ.map fun ω => ((F (S ω, W ω), W ω), T ω) := by
    change (μ.map fun ω => ((S ω, W ω), T ω)).map f = _
    rw [Measure.map_map hf ((hS.prodMk hW).prodMk hT)]
    rfl
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff (hS.prodMk hW).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff ((hS.prodMk hW).prodMk hT).aemeasurable).mpr inferInstance
  change klDiv (μ.map fun ω => ((F (S ω, W ω), W ω), T ω))
    ((μ.map fun ω => (F (S ω, W ω), W ω)) ⊗ₘ K) = klDiv J (M ⊗ₘ K)
  rw [← hj, ← hm, ← hr]
  exact kl_transport J (M ⊗ₘ K) hf hg hi

/-- Adding a measurable function of the conditioning variable preserves
    the first variable's conditional information. -/
theorem conditionalInfo_add_known [AddGroup A] [MeasurableAdd₂ A] [MeasurableSub₂ A]
    {a : C → A} (ha : Measurable a) (hS : Measurable S) (hT : Measurable T)
    (hW : Measurable W) :
    conditionalInfo μ (fun ω => S ω + a (W ω)) T W = conditionalInfo μ S T W := by
  let F : A × C → A := fun p => p.1 + a p.2
  let G : A × C → A := fun p => p.1 - a p.2
  have hF : Measurable F := measurable_fst.add (ha.comp measurable_snd)
  have hG : Measurable G := measurable_fst.sub (ha.comp measurable_snd)
  have hFG (x : A) (c : C) : G (F (x, c), c) = x := add_sub_cancel_right _ _
  change conditionalInfo μ (fun ω => F (S ω, W ω)) T W = conditionalInfo μ S T W
  exact @conditionalInfo_recode_left Ω A B C _ _ _ _ μ _ S T W _ _ F G hS hT hW hF hG hFG

end Shift

/-- Independent side information does not change the mutual information
    of the pair. -/
theorem conditionalInfo_of_independent [StandardBorelSpace B] [Nonempty B]
    (hS : Measurable S) (hT : Measurable T) (hW : Measurable W)
    (hind : IndepFun (fun ω => (S ω, T ω)) W μ) :
    conditionalInfo μ S T W = info μ S T := by
  let P := μ.map fun ω => (S ω, T ω)
  let Q := (μ.map S).prod (μ.map T)
  let R := μ.map W
  let L : (A × B) × C → A × (B × C) := fun p => (p.1.1, p.1.2, p.2)
  let L' : A × (B × C) → (A × B) × C := fun p => ((p.1, p.2.1), p.2.2)
  have hL : Measurable L := by unfold L; fun_prop
  have hL' : Measurable L' := by unfold L'; fun_prop
  have hST := hS.prodMk hT
  have hm := hind.map_prod_eq_prod_map_map hST.aemeasurable hW.aemeasurable
  have hSW : IndepFun S W μ := hind.comp measurable_fst measurable_id
  have hTW : IndepFun T W μ := hind.comp measurable_snd measurable_id
  have hSW := hSW.map_prod_eq_prod_map_map hS.aemeasurable hW.aemeasurable
  have hTW := hTW.map_prod_eq_prod_map_map hT.aemeasurable hW.aemeasurable
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hST.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have hp : (P.prod R).map L = μ.map fun ω => (S ω, T ω, W ω) := by
    change (((μ.map fun ω => (S ω, T ω)).prod (μ.map W)).map L) = _
    rw [← hm, Measure.map_map hL (hST.prodMk hW)]
    rfl
  have hq : (Q.prod R).map L = (μ.map S).prod (μ.map fun ω => (T ω, W ω)) := by
    rw [hTW]
    exact Measure.prodAssoc_prod
  have hkl := kl_transport (P.prod R) (Q.prod R) hL hL' (fun _ => rfl)
  have hk : klDiv (P.prod R) (Q.prod R) = klDiv P Q := by
    simpa only [Measure.compProd_const] using klDiv_compProd_left P Q (Kernel.const (A × B) R)
  rw [hp, hq, hk] at hkl
  have hswap : info μ S (fun ω => (W ω, T ω)) = info μ S (fun ω => (T ω, W ω)) := by
    let f : A × (C × B) → A × (B × C) := Prod.map id Prod.swap
    let g : A × (B × C) → A × (C × B) := Prod.map id Prod.swap
    have hf : Measurable f := measurable_id.prodMap measurable_swap
    have hg : Measurable g := measurable_id.prodMap measurable_swap
    have h := kl_transport (μ.map fun ω => (S ω, W ω, T ω))
      ((μ.map S).prod (μ.map fun ω => (W ω, T ω))) hf hg (fun _ => rfl)
    unfold f at h
    unfold info
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
      Measure.map_map measurable_swap (hW.prodMk hT),
      Measure.map_map (measurable_id.prodMap measurable_swap) (hS.prodMk (hW.prodMk hT))] at h
    exact h.symm
  have hz : info μ S W = 0 := by
    unfold info
    rw [hSW, klDiv_self]
  rw [info_chain hS hT hW, hz, zero_add] at hswap
  exact hswap.trans hkl

end Networks.NoisyGaussian
