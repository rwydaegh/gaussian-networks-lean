import Networks.RelayObs
import Networks.RelayCuts
import Networks.AccountingCut

/-!
The receivers on each cut have independent noise, conditional on their
upstream experiment. For the gate cut, the independent local noise included
in the corresponding gate label is counted exactly once.
-/

noncomputable section

namespace Networks

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Classical ProbabilityTheory

section Information

variable {Ω A D E N : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D]
  [MeasurableSpace E] [MeasurableSpace N] [StandardBorelSpace D] [Nonempty D]
  [StandardBorelSpace A] [Nonempty A] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → A} {U : Ω → D} {Z : Ω → N} {f : D × N → E}

omit [StandardBorelSpace A] [Nonempty A] in
private theorem conditionalInfo_self (hY : Measurable Y) (hU : Measurable U) :
    conditionalInfo μ Y U U = 0 := by
  let J := μ.map fun w => (Y w, U w)
  have he : J.map Prod.snd = μ.map U := by
    unfold J
    rw [Measure.map_map measurable_snd (hY.prodMk hU)]
    rfl
  have hc : ∀ᵐ u ∂J.map Prod.snd, condDistrib U U μ u = Kernel.id u := by
    rw [he]
    exact condDistrib_self hU.aemeasurable
  let L : Kernel (A × D) D := (condDistrib U U μ).comap Prod.snd measurable_snd
  let R : Kernel (A × D) D := Kernel.deterministic Prod.snd measurable_snd
  have hk : ⇑L =ᵐ[J] ⇑R := by
    unfold L R
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hc] with p hp
    rw [Kernel.comap_apply, hp, Kernel.id_apply, Kernel.deterministic_apply]
  have hm := Measure.compProd_congr hk
  unfold L R J at hm
  unfold conditionalInfo
  rw [hm, Measure.compProd_deterministic,
    Measure.map_map (show Measurable (fun a : A × D => (a, a.2)) by fun_prop) (hY.prodMk hU)]
  exact klDiv_self _

/-- Adding another observation to the upstream data gives no extra
information about a receiver driven by those data and fresh noise. -/
theorem info_noise_fresh (hY : Measurable Y) (hU : Measurable U) (hZ : Measurable Z)
    (hf : Measurable f) (hi : IndepFun (fun w => (Y w, U w)) Z μ) :
    info μ (fun w => (Y w, U w)) (fun w => f (U w, Z w)) =
      info μ U (fun w => f (U w, Z w)) := by
  have hi' : IndepFun (fun w => ((U w, U w), Y w)) Z μ :=
    hi.comp ((measurable_snd.prodMk measurable_snd).prodMk measurable_fst) measurable_id
  have hc := conditionalInfo_noise hU hY hU hZ hi' hf
  rw [conditionalInfo_comm hU hY hU, conditionalInfo_self hY hU] at hc
  have hv : Measurable (fun w => f (U w, Z w)) := hf.comp (hU.prodMk hZ)
  rw [info_comm (hY.prodMk hU) hv, info_comm hU hv]
  have hswap : info μ (fun w => f (U w, Z w)) (fun w => (Y w, U w)) =
      info μ (fun w => f (U w, Z w)) (fun w => (U w, Y w)) := by
    apply le_antisymm
    · exact info_noise hv (hU.prodMk hY) measurable_const (indepFun_const_right _ ())
        (w := fun p => p.1.swap) (measurable_swap.comp measurable_fst)
    · exact info_noise hv (hY.prodMk hU) measurable_const (indepFun_const_right _ ())
        (w := fun p => p.1.swap) (measurable_swap.comp measurable_fst)
  rw [hswap, info_chain hv hY hU, nonpos_iff_eq_zero.mp hc, add_zero]

end Information

namespace RelayChannel

open Accounting

variable {ι J E : Type} [Fintype ι] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {n : ℕ} (H : RelayChannel ι) (c : RelayCode ι n) {U B : Set ι}

/-- A physical observation on the boundary uses the upstream noises
and its own noise only. -/
theorem observed_on_upstream (hc : H.Cut U B) (i : ι) (hi : i ∈ B)
    {S : Set ι} (hs : U ⊆ S) (his : i ∈ S) (w : c.Base) :
    H.observed c i (upstream c S w) = H.observed c i w := by
  have ht (j : ι) (hj : j ∈ U) :
      H.transmit c j (upstream c S w) = H.transmit c j w :=
    H.transmit_congr c U (fun x y hx h => hc.parents x y (Or.inl hx) h)
      (upstream c S w) w rfl (fun x hx => by simp [upstream, mask, hs hx]) j hj
  have hn : (upstream c S w).2 i = w.2 i := by simp [upstream, mask, his]
  rw [observed, observed, hn]
  refine congrArg (fun z : Space n => (H.source i : ℝ) • c.send w.1 + z + w.2 i) ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : H.gain i j = 0
  · simp [h]
  rw [ht j (hc.parents i j (Or.inr hi) h)]

/-- A family of observations with disjoint sets of fresh receiver noises.
Keeping any other subset of observations together with the upstream data
does not increase its information on the remaining observation. -/
theorem fresh_family [Fintype J] {Y : c.Base → J → E} (hY : Measurable Y) {X : Set J}
    (T : J → Set ι) (ht : ∀ i ∈ X, Disjoint U (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hdep : ∀ i ∈ X, ∀ S : Set ι, U ⊆ S → T i ⊆ S → ∀ w : c.Base,
      Y (upstream c S w) i = Y w i)
    (S : Set J) (hs : S ⊆ X) (i : J) (hi : i ∈ X) (his : i ∉ S) :
    info c.baseLaw (fun w => (KL.pick S (Y w), upstream c U w)) (fun w => Y w i) =
      info c.baseLaw (upstream c U) (fun w => Y w i) := by
  let V := (T i)ᶜ
  have hu : U ⊆ V := fun _ h => Set.disjoint_left.mp (ht i hi) h
  have hsub : (fun w => KL.pick S (Y (upstream c V w))) = fun w => KL.pick S (Y w) := by
    funext w j
    have hji : j.val ≠ i := fun h => his (h ▸ j.property)
    exact hdep j (hs j.property) V hu (fun _ h => Set.disjoint_left.mp (hd j i hji) h) w
  have huu : (upstream c U ∘ upstream c V) = upstream c U := by
    funext w
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j ∈ U
    · simp [upstream, mask, hj, hu hj]
    · simp [upstream, mask, hj]
  have hP : Measurable (fun w => KL.pick S (Y w)) := (KL.measurable_pick S).comp hY
  have hind : IndepFun (fun w => (KL.pick S (Y w), upstream c U w))
      (fun w => mask (T i) w.2) c.baseLaw := by
    have hm := (upstream_indep c (show Disjoint V (T i) from disjoint_compl_left)).comp
      (hP.prodMk (measurable_upstream c U)) measurable_id
    change IndepFun (fun w => (KL.pick S (Y (upstream c V w)),
      (upstream c U ∘ upstream c V) w)) _ _ at hm
    rw [huu] at hm
    simp only [show ∀ w, KL.pick S (Y (upstream c V w)) = KL.pick S (Y w)
      from congrFun hsub] at hm
    exact hm
  let f := fun p : c.Base × (ι → Space n) => Y (p.1.1, p.1.2 + p.2) i
  have hf : Measurable f := ((measurable_pi_apply i).comp hY).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have he : (fun w : c.Base => f (upstream c U w, mask (T i) w.2)) = fun w => Y w i := by
    funext w
    have ha : mask U w.2 + mask (T i) w.2 = mask (U ∪ T i) w.2 := by
      funext j
      by_cases hj : j ∈ U
      · simp [mask, hj, Set.disjoint_left.mp (ht i hi) hj]
      · simp [mask, hj]
    simp only [f, upstream, ha]
    exact hdep i hi _ Set.subset_union_left Set.subset_union_right w
  have hm := info_noise_fresh hP (measurable_upstream c U)
    ((measurable_mask (T i)).comp measurable_snd) hf hind
  simp only [Function.comp_apply] at hm
  rw [he] at hm
  exact hm

end RelayChannel

namespace Parity

open RelayChannel Accounting

variable {m k n : ℕ} (H : ScalarIC (Fin k)) (aux : Gains m (Fin k))
  (c : RelayCode (Node m (Fin k)) n)
local notation "N" => physical H aux

/-- Assign the independent receiver noises included in each label.
Only the gate and destination observations are used on their respective cuts. -/
def freshNodes : Obs m k → Set (Node m (Fin k))
  | .a a i => {.A a i, .E a i}
  | .b a i => {.B a i, .H a i}
  | .v a i => {.U a i}
  | .l a i => {.F a i}
  | .d a i => {.D a i}
  | .j => {.J}
  | .z => {.Z}

theorem freshNodes_disjoint (i other : Obs m k) (h : i ≠ other) :
    Disjoint (freshNodes i) (freshNodes other) := by
  cases i <;> cases other <;> simp [freshNodes, Set.disjoint_left] at * <;> grind

private theorem gate_member (x : Obs m k) :
    x ∈ gates ∪ Z ↔
      (∃ a i, x = .a a i) ∨ (∃ a i, x = .b a i) ∨ x = .j ∨ x = .z := by
  cases x <;> simp [gates, Accounting.side, J, col, B, Accounting.row, A, Z]

private theorem dest_member (x : Obs m k) :
    x ∈ dest ∪ Z ↔ (∃ a i, x = .l a i) ∨ (∃ a i, x = .d a i) ∨ x = .z := by
  cases x <;> simp [dest, L, D, Z]

theorem gate_fresh (S : Set (Obs m k)) (hs : S ⊆ gates ∪ Z)
    (i : Obs m k) (hi : i ∈ gates ∪ Z) (his : i ∉ S) :
    info c.baseLaw (fun w => (project H aux c S w, upstream c gateUpstream w))
      (fun w => observations H aux c w i) =
    info c.baseLaw (upstream c gateUpstream) (fun w => observations H aux c w i) := by
  refine fresh_family c (measurable_observations H aux c) freshNodes ?_
    freshNodes_disjoint ?_ S hs i hi his
  · intro other hj
    rcases (gate_member other).mp hj with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl | rfl <;>
      simp [freshNodes, gateUpstream, level]
  · intro other hj T hu ht w
    have hc : (N).Cut gateUpstream gateBoundary := gateCut H aux _ _
    have ho (v : Node m (Fin k)) (hv : v ∈ gateBoundary) (htv : v ∈ T) :=
      (N).observed_on_upstream c hc v hv hu htv w
    have he (v : Node m (Fin k)) (hv : v ∈ T) : (upstream c T w).2 v = w.2 v := by
      simp [upstream, mask, hv]
    rcases (gate_member other).mp hj with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl | rfl
    · exact Prod.ext (ho (.A a l) rfl (ht (by simp [freshNodes])))
        (he (.E a l) (ht (by simp [freshNodes])))
    · exact Prod.ext (ho (.B a l) rfl (ht (by simp [freshNodes])))
        (he (.H a l) (ht (by simp [freshNodes])))
    · exact Prod.ext (ho .J rfl (ht (by simp [freshNodes]))) rfl
    · exact Prod.ext (ho .Z rfl (ht (by simp [freshNodes]))) rfl

theorem dest_fresh (S : Set (Obs m k)) (hs : S ⊆ dest ∪ Z)
    (i : Obs m k) (hi : i ∈ dest ∪ Z) (his : i ∉ S) :
    info c.baseLaw (fun w => (project H aux c S w, upstream c destUpstream w))
      (fun w => observations H aux c w i) =
    info c.baseLaw (upstream c destUpstream) (fun w => observations H aux c w i) := by
  refine fresh_family c (measurable_observations H aux c) freshNodes ?_
    freshNodes_disjoint ?_ S hs i hi his
  · intro other hj
    rcases (dest_member other).mp hj with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl <;>
      simp [freshNodes, destUpstream, destBoundary, level]
  · intro other hj T hu ht w
    have hc : (N).Cut destUpstream destBoundary := destCut H aux _ _
    have ho (v : Node m (Fin k)) (hv : v ∈ destBoundary) (htv : v ∈ T) :=
      (N).observed_on_upstream c hc v hv hu htv w
    rcases (dest_member other).mp hj with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl
    · exact Prod.ext (ho (.F a l) (Or.inl rfl) (ht (by simp [freshNodes]))) rfl
    · exact Prod.ext (ho (.D a l) (Or.inl rfl) (ht (by simp [freshNodes]))) rfl
    · exact Prod.ext (ho .Z (Or.inr rfl) (ht (by simp [freshNodes]))) rfl

/-- If every physical boundary reading is the first coordinate of some
label in the projection, data processing gives the projected cut bound. -/
private theorem projected_message {U B : Set (Node m (Fin k))} (hc : (N).Cut U B)
    (X : Set (Obs m k))
    (hread : ∀ i : B, ∃ t : X, ∀ w : c.Base,
      (project H aux c X w t).1 = (N).observed c i.val w)
    (hf : info c.baseLaw (upstream c U) (project H aux c X) ≠ ∞) :
    (N).messageInfo c ≤ (info c.baseLaw (upstream c U) (project H aux c X)).toReal := by
  choose t ht using hread
  let f := fun (y : X → Label n) (i : Node m (Fin k)) =>
    if h : i ∈ B then (y (t ⟨i, h⟩)).1 else 0
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ B
    · simp only [f, dite_eq_left h]
      exact (measurable_pi_apply _).fst
    · simp only [f, dite_eq_right h]
      exact measurable_const
  have he : f ∘ project H aux c X = (N).boundary c B := by
    funext w i
    by_cases h : i ∈ B
    · simpa only [Function.comp_apply, f, dite_eq_left h, boundary, mask, ite_eq_left h] using
        ht ⟨i, h⟩ w
    · simp [f, h, boundary, mask]
  have hu := KL.info_map_le c.baseLaw (measurable_upstream c U)
    (measurable_project H aux c X) hm
  rw [he] at hu
  rw [messageInfo_eq]
  exact ENNReal.toReal_mono hf (((N).info_le_cutInfo c hc).trans hu)

/-- The gate projection includes additional independent local noises,
which the decoder need not use when recovering the actual cut. -/
theorem gate_message
    (hf : info c.baseLaw (upstream c gateUpstream) (project H aux c (gates ∪ Z)) ≠ ∞) :
    (N).messageInfo c ≤
      (info c.baseLaw (upstream c gateUpstream) (project H aux c (gates ∪ Z))).toReal := by
  refine projected_message H aux c (gateCut H aux _ _) _ ?_ hf
  rintro ⟨i, hi⟩
  rcases (mem_gateBoundary i).mp hi with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl | rfl
  · exact ⟨⟨.a a l, (gate_member _).mpr (Or.inl ⟨a, l, rfl⟩)⟩, fun _ => rfl⟩
  · exact ⟨⟨.b a l, (gate_member _).mpr (Or.inr (Or.inl ⟨a, l, rfl⟩))⟩, fun _ => rfl⟩
  · exact ⟨⟨.j, (gate_member _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩, fun _ => rfl⟩
  · exact ⟨⟨.z, (gate_member _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩, fun _ => rfl⟩

theorem dest_message
    (hf : info c.baseLaw (upstream c destUpstream) (project H aux c (dest ∪ Z)) ≠ ∞) :
    (N).messageInfo c ≤
      (info c.baseLaw (upstream c destUpstream) (project H aux c (dest ∪ Z))).toReal := by
  refine projected_message H aux c (destCut H aux _ _) _ ?_ hf
  rintro ⟨i, hi⟩
  rcases (mem_destBoundary i).mp hi with ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | rfl
  · exact ⟨⟨.d a l, (dest_member _).mpr (Or.inr (Or.inl ⟨a, l, rfl⟩))⟩, fun _ => rfl⟩
  · exact ⟨⟨.l a l, (dest_member _).mpr (Or.inl ⟨a, l, rfl⟩)⟩, fun _ => rfl⟩
  · exact ⟨⟨.z, (dest_member _).mpr (Or.inr (Or.inr rfl))⟩, fun _ => rfl⟩

end Parity
end Networks
