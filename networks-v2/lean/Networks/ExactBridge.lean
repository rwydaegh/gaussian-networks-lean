import Networks.ExactBridgeCuts
import Networks.ExactObs
import Networks.RelayFresh

/-!
The physical cuts retain the first coordinate of each relevant label.
At the entrance the other coordinates hold local receiver noises.
The optional branch has its own label on both cuts.
-/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open RelayChannel Accounting
open scoped ENNReal Classical

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g

def gateIndices : Set (Option (Obs k k)) := {x | match x with
  | none => True
  | some i => i ∈ gates}

def destIndices : Set (Option (Obs k k)) := {x | match x with
  | none => True
  | some i => i ∈ dest ∪ Z}

def gateLabels (w : c.Base) : Option (Obs k k) → Label n
  | none => ((N).observed c .branch w, 0, 0)
  | some i => gateObs H G g c w i

def destLabels (w : c.Base) : Option (Obs k k) → Label n
  | none => ((N).observed c .branch w, 0, 0)
  | some i => observations H G g c w i

theorem measurable_gateLabels : Measurable (gateLabels H G g c) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact ((N).measurable_observed c .branch).prodMk measurable_const
  | some i => exact (measurable_pi_apply i).comp (measurable_gateObs H G g c)

theorem measurable_destLabels : Measurable (destLabels H G g c) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact ((N).measurable_observed c .branch).prodMk measurable_const
  | some i => exact (measurable_pi_apply i).comp (measurable_observations H G g c)

def gateNodes : Option (Obs k k) → Set (Node k (Fin k))
  | none => {.branch}
  | some (.a t i) => {.A t i, .E t i}
  | some (.b t i) => {.B t i, .H t i, .L t i}
  | some .j => {.W, .Y}
  | _ => ∅

def destNodes : Option (Obs k k) → Set (Node k (Fin k))
  | none => {.branch}
  | some (.d t i) => {.D t i}
  | some (.l t i) => {.Lout t i}
  | some .z => {.Z}
  | _ => ∅

theorem gateNodes_disjoint (x y : Option (Obs k k)) (h : x ≠ y) :
    Disjoint (gateNodes x) (gateNodes y) := by
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some y => cases y <;> simp [gateNodes]
  | some x =>
    cases y with
    | none => cases x <;> simp [gateNodes]
    | some y =>
      cases x <;> cases y <;> simp [gateNodes, Set.disjoint_left] at * <;> grind

theorem destNodes_disjoint (x y : Option (Obs k k)) (h : x ≠ y) :
    Disjoint (destNodes x) (destNodes y) := by
  cases x with
  | none =>
    cases y with
    | none => exact (h rfl).elim
    | some y => cases y <;> simp [destNodes]
  | some x =>
    cases y with
    | none => cases x <;> simp [destNodes]
    | some y =>
      cases x <;> cases y <;> simp [destNodes, Set.disjoint_left] at * <;> grind

private theorem mem_gateObs (x : Obs k k) : x ∈ gates ↔
    (∃ t i, x = .a t i) ∨ (∃ t i, x = .b t i) ∨ x = .j := by
  cases x <;> simp [gates, Accounting.side, J, col, B, Accounting.row, A]

private theorem mem_destObs (x : Obs k k) : x ∈ dest ∪ Z ↔
    (∃ t i, x = .d t i) ∨ (∃ t i, x = .l t i) ∨ x = .z := by
  cases x <;> simp [dest, Accounting.D, L, Z]

theorem gateNodes_fresh (x : Option (Obs k k)) (hx : x ∈ gateIndices) :
    Disjoint gateUpstream (gateNodes x) := by
  cases x with
  | none => simp [gateNodes, gateUpstream, level]
  | some x =>
    rcases (mem_gateObs x).mp hx with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩ | rfl <;>
      simp [gateNodes, gateUpstream, level]

theorem destNodes_fresh (x : Option (Obs k k)) (hx : x ∈ destIndices) :
    Disjoint destUpstream (destNodes x) := by
  cases x with
  | none => simp [destNodes, destUpstream, destBoundary, level]
  | some x =>
    rcases (mem_destObs x).mp hx with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩ | rfl <;>
      simp [destNodes, destUpstream, destBoundary, level]

theorem gateLabels_upstream (x : Option (Obs k k)) (hx : x ∈ gateIndices)
    (T : Set (Node k (Fin k))) (hu : gateUpstream ⊆ T) (ht : gateNodes x ⊆ T)
    (w : c.Base) : gateLabels H G g c (upstream c T w) x = gateLabels H G g c w x := by
  have ho (v : Node k (Fin k)) (hv : v ∈ gateBoundary) (htv : v ∈ T) :=
    (N).observed_on_upstream c (gateCut H G g) v hv hu htv w
  have hn (v : Node k (Fin k)) (hv : v ∈ T) : (upstream c T w).2 v = w.2 v := by
    simp [upstream, mask, hv]
  cases x with
  | none => exact Prod.ext (ho .branch rfl (ht (by simp [gateNodes]))) rfl
  | some x =>
    rcases (mem_gateObs x).mp hx with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩ | rfl
    · exact Prod.ext (ho (.A t i) rfl (ht (by simp [gateNodes])))
        (Prod.ext (hn (.E t i) (ht (by simp [gateNodes]))) rfl)
    · exact Prod.ext (ho (.B t i) rfl (ht (by simp [gateNodes])))
        (Prod.ext (hn (.H t i) (ht (by simp [gateNodes])))
          (hn (.L t i) (ht (by simp [gateNodes]))))
    · exact Prod.ext (ho .W rfl (ht (by simp [gateNodes])))
        (Prod.ext (hn .Y (ht (by simp [gateNodes]))) rfl)

theorem destLabels_upstream (x : Option (Obs k k)) (hx : x ∈ destIndices)
    (T : Set (Node k (Fin k))) (hu : destUpstream ⊆ T) (ht : destNodes x ⊆ T)
    (w : c.Base) : destLabels H G g c (upstream c T w) x = destLabels H G g c w x := by
  have ho (v : Node k (Fin k)) (hv : v ∈ destBoundary) (htv : v ∈ T) :=
    (N).observed_on_upstream c (destCut H G g) v hv hu htv w
  cases x with
  | none =>
    exact Prod.ext (ho .branch (Or.inr (Or.inr rfl)) (ht (by simp [destNodes]))) rfl
  | some x =>
    rcases (mem_destObs x).mp hx with ⟨t, i, rfl⟩ | ⟨t, i, rfl⟩ | rfl
    · exact Prod.ext (ho (.D t i) (Or.inl rfl) (ht (by simp [destNodes]))) rfl
    · exact Prod.ext (ho (.Lout t i) (Or.inl rfl) (ht (by simp [destNodes]))) rfl
    · exact Prod.ext (ho .Z (Or.inr (Or.inl rfl)) (ht (by simp [destNodes]))) rfl

theorem gate_fresh (S : Set (Option (Obs k k))) (hs : S ⊆ gateIndices)
    (i : Option (Obs k k)) (hi : i ∈ gateIndices) (his : i ∉ S) :
    info c.baseLaw (fun w => (KL.pick S (gateLabels H G g c w), upstream c gateUpstream w))
      (fun w => gateLabels H G g c w i) =
    info c.baseLaw (upstream c gateUpstream) (fun w => gateLabels H G g c w i) :=
  fresh_family c (measurable_gateLabels H G g c) gateNodes gateNodes_fresh
    gateNodes_disjoint (gateLabels_upstream H G g c) S hs i hi his

theorem gateCore_fresh (S : Set (Obs k k)) (hs : S ⊆ gates)
    (i : Obs k k) (hi : i ∈ gates) (his : i ∉ S) :
    info c.baseLaw (fun w => (gateProject H G g c S w, upstream c gateUpstream w))
      (fun w => gateObs H G g c w i) =
    info c.baseLaw (upstream c gateUpstream) (fun w => gateObs H G g c w i) :=
  fresh_family c (measurable_gateObs H G g c) (fun x => gateNodes (some x))
    (fun x hx => gateNodes_fresh (some x) hx)
    (fun x y h => gateNodes_disjoint (some x) (some y) (fun h' => h (Option.some.inj h')))
    (fun x hx => gateLabels_upstream H G g c (some x) hx) S hs i hi his

theorem dest_fresh (S : Set (Option (Obs k k))) (hs : S ⊆ destIndices)
    (i : Option (Obs k k)) (hi : i ∈ destIndices) (his : i ∉ S) :
    info c.baseLaw (fun w => (KL.pick S (destLabels H G g c w), upstream c destUpstream w))
      (fun w => destLabels H G g c w i) =
    info c.baseLaw (upstream c destUpstream) (fun w => destLabels H G g c w i) :=
  fresh_family c (measurable_destLabels H G g c) destNodes destNodes_fresh
    destNodes_disjoint (destLabels_upstream H G g c) S hs i hi his

private theorem boundary_decoder {J : Type} [Fintype J] {B : Set (Node k (Fin k))}
    (X : Set J) (Y : c.Base → J → Label n)
    (hread : ∀ i : B, ∃ t : X, ∀ w : c.Base,
      (KL.pick X (Y w) t).1 = (N).observed c i.val w) :
    ∃ f : (X → Label n) → (Node k (Fin k) → Space n), Measurable f ∧
      f ∘ (fun w => KL.pick X (Y w)) = (N).boundary c B := by
  choose t ht using hread
  let f := fun (y : X → Label n) (i : Node k (Fin k)) =>
    if h : i ∈ B then (y (t ⟨i, h⟩)).1 else 0
  refine ⟨f, ?_, ?_⟩
  · apply Measurable.of_eval
    intro i
    by_cases h : i ∈ B
    · simp only [f, dite_eq_left h]
      exact (measurable_pi_apply _).fst
    · simp only [f, dite_eq_right h]
      exact measurable_const
  · funext w i
    by_cases h : i ∈ B
    · simpa only [Function.comp_apply, f, dite_eq_left h, boundary, mask, ite_eq_left h] using
        ht ⟨i, h⟩ w
    · simp [f, h, boundary, mask]

theorem gateBoundary_decoder :
    ∃ f : (gateIndices → Label n) → (Node k (Fin k) → Space n), Measurable f ∧
      f ∘ (fun w => KL.pick gateIndices (gateLabels H G g c w)) = (N).boundary c gateBoundary := by
  apply boundary_decoder H G g c
  rintro ⟨i, hi⟩
  rcases (mem_gateBoundary i).mp hi with ⟨t, l, rfl⟩ | ⟨t, l, rfl⟩ | rfl | rfl
  · exact ⟨⟨some (.a t l), (mem_gateObs _).mpr (Or.inl ⟨t, l, rfl⟩)⟩, fun _ => rfl⟩
  · exact ⟨⟨some (.b t l), (mem_gateObs _).mpr (Or.inr (Or.inl ⟨t, l, rfl⟩))⟩, fun _ => rfl⟩
  · exact ⟨⟨some .j, (mem_gateObs _).mpr (Or.inr (Or.inr rfl))⟩, fun _ => rfl⟩
  · exact ⟨⟨none, trivial⟩, fun _ => rfl⟩

theorem destBoundary_decoder :
    ∃ f : (destIndices → Label n) → (Node k (Fin k) → Space n), Measurable f ∧
      f ∘ (fun w => KL.pick destIndices (destLabels H G g c w)) = (N).boundary c destBoundary := by
  apply boundary_decoder H G g c
  rintro ⟨i, hi⟩
  rcases (mem_destBoundary i).mp hi with ⟨t, l, rfl⟩ | ⟨t, l, rfl⟩ | rfl | rfl
  · exact ⟨⟨some (.d t l), (mem_destObs _).mpr (Or.inl ⟨t, l, rfl⟩)⟩, fun _ => rfl⟩
  · exact ⟨⟨some (.l t l), (mem_destObs _).mpr (Or.inr (Or.inl ⟨t, l, rfl⟩))⟩, fun _ => rfl⟩
  · exact ⟨⟨some .z, (mem_destObs _).mpr (Or.inr (Or.inr rfl))⟩, fun _ => rfl⟩
  · exact ⟨⟨none, trivial⟩, fun _ => rfl⟩

theorem gate_message
    (hf : info c.baseLaw (upstream c gateUpstream)
      (fun w => KL.pick gateIndices (gateLabels H G g c w)) ≠ ∞) :
    (N).messageInfo c ≤ (info c.baseLaw (upstream c gateUpstream)
      (fun w => KL.pick gateIndices (gateLabels H G g c w))).toReal := by
  obtain ⟨f, hfm, he⟩ := gateBoundary_decoder H G g c
  have hb := KL.info_map_le c.baseLaw (measurable_upstream c gateUpstream)
    ((KL.measurable_pick gateIndices).comp (measurable_gateLabels H G g c)) hfm
  change f ∘ KL.pick gateIndices ∘ gateLabels H G g c = _ at he
  rw [he] at hb
  rw [messageInfo_eq]
  exact ENNReal.toReal_mono hf (((N).info_le_cutInfo c (gateCut H G g)).trans hb)

theorem dest_message
    (hf : info c.baseLaw (upstream c destUpstream)
      (fun w => KL.pick destIndices (destLabels H G g c w)) ≠ ∞) :
    (N).messageInfo c ≤ (info c.baseLaw (upstream c destUpstream)
      (fun w => KL.pick destIndices (destLabels H G g c w))).toReal := by
  obtain ⟨f, hfm, he⟩ := destBoundary_decoder H G g c
  have hb := KL.info_map_le c.baseLaw (measurable_upstream c destUpstream)
    ((KL.measurable_pick destIndices).comp (measurable_destLabels H G g c)) hfm
  change f ∘ KL.pick destIndices ∘ destLabels H G g c = _ at he
  rw [he] at hb
  rw [messageInfo_eq]
  exact ENNReal.toReal_mono hf (((N).info_le_cutInfo c (destCut H G g)).trans hb)

theorem info_le_dest_info :
    info c.law (fun w => w.1.1) ((N).received c) ≤
      info c.baseLaw Prod.fst (fun w => KL.pick destIndices (destLabels H G g c w)) := by
  obtain ⟨f, hfm, he⟩ := destBoundary_decoder H G g c
  have hb := KL.info_map_le c.baseLaw measurable_fst
    ((KL.measurable_pick destIndices).comp (measurable_destLabels H G g c)) hfm
  change f ∘ KL.pick destIndices ∘ destLabels H G g c = _ at he
  rw [he] at hb
  exact (info_le_dest_boundary H G g c).trans hb

end Networks.Exact.Phys
