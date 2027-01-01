import Networks.ExactObs
import Networks.ExactRows
import Networks.ExactMix
import Networks.RelayBridge
import Networks.AccountingCut

/-!
The row experiments and cell information bounds in the physical profile.
-/

noncomputable section

namespace Networks.Exact.Phys

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open Accounting
open scoped ENNReal

variable {k n : ℕ} (H : ScalarIC (Fin k)) (G : Gains k (Fin k)) (g : ℚ)
  (c : RelayCode (Node k (Fin k)) n)
local notation "N" => channel H G g
local notation "tx" => RelayChannel.transmit (channel H G g) c

theorem encoder_eq_transmit (t i : Fin k) (w : c.Base) :
    encoder G c t i (labels H G g c t w i) = tx (.E t i) w := by
  rw [RelayChannel.transmit_eq N c (.E t i), Wiring.observed_E]
  simp only [encoder, labels]
  rw [RelayChannel.transmit_eq N c (.A t i)]

/-- The expected energy in the row experiment is the actual energy at E. -/
theorem row_average (hUnit : ∀ i, H.power i = 1) (hp : (N).average c) (t : Fin k) :
    H.average (labelLaw H G g c t) (encoder G c t) := by
  intro i
  have hm : Measurable (fun x : Fin k → Label n => ‖encoder G c t i (x i)‖ ^ 2) :=
    ((measurable_encoder G c t i).comp (measurable_pi_apply i)).norm.pow_const 2
  have hl := (measurable_labels H G g c t).aemeasurable (μ := c.baseLaw)
  have he := hp.2 (.E t i)
  unfold labelLaw
  constructor
  · apply (integrable_map_measure hm.aestronglyMeasurable hl).mpr
    simpa only [Function.comp_def, encoder_eq_transmit] using he.1
  · rw [integral_map hl hm.aestronglyMeasurable, hUnit, Rat.cast_one, mul_one]
    simpa only [encoder_eq_transmit] using he.2

open RelayChannel in
private theorem fresh_U (t i : Fin k) :
    IndepFun (fun w => (project H G g c Accounting.side w, labels H G g c t w))
      (fun w => w.2 (.U t i)) c.baseLaw := by
  let T : Set (Node k (Fin k)) := {v | level v ≤ 3}
  let U : Set (Node k (Fin k)) := {.U t i}
  have hd : Disjoint T U := by simp [T, U, level]
  have hp (v u : Node k (Fin k)) (hv : v ∈ T) (hu : (N).gain v u ≠ 0) : u ∈ T :=
    (acyclic H G g v u hu).le.trans hv
  have hn (w : c.Base) (u : Node k (Fin k)) (hu : u ∈ T) :
      (upstream c T w).2 u = w.2 u := by simp [upstream, mask, hu]
  have ht (w : c.Base) (u : Node k (Fin k)) (hu : u ∈ T) :
      tx u (upstream c T w) = tx u w :=
    (N).transmit_congr c T hp (upstream c T w) w rfl (hn w) u hu
  have ho (w : c.Base) (v : Node k (Fin k)) (hv : v ∈ T) :
      (N).observed c v (upstream c T w) = (N).observed c v w := by
    rw [RelayChannel.observed, RelayChannel.observed, hn w v hv]
    refine congrArg (fun z : Space n => ((N).source v : ℝ) • c.send w.1 + z + w.2 v) ?_
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : (N).gain v u = 0
    · simp [h]
    · rw [ht w u (hp v u hv h)]
  have hs : project H G g c Accounting.side ∘ upstream c T =
      project H G g c Accounting.side := by
    funext w o
    rcases o with ⟨o, ho'⟩
    simp only [Accounting.side, J, col, B, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion] at ho'
    rcases ho' with rfl | ⟨j, a, rfl⟩
    · simp only [Function.comp_apply, project, KL.pick, observations, residualJ, scale]
      rw [ho w .W (by simp [T, level]), hn w .Y (by simp [T, level]),
        ht w .X (by simp [T, level]), hn w .J (by simp [T, level])]
    · simp only [Function.comp_apply, project, KL.pick, observations]
      rw [ho w (.B a j) (by simp [T, level]), hn w (.H a j) (by simp [T, level]),
        hn w (.L a j) (by simp [T, level])]
  have hl : labels H G g c t ∘ upstream c T = labels H G g c t := by
    funext w j
    simp only [Function.comp_apply, labels]
    rw [ho w (.A t j) (by simp [T, level]), hn w (.E t j) (by simp [T, level])]
  have hi := (upstream_indep c hd).comp
    ((measurable_project H G g c Accounting.side).prodMk (measurable_labels H G g c t))
    (measurable_pi_apply (Node.U t i))
  change IndepFun (fun w => ((project H G g c Accounting.side ∘ upstream c T) w,
    (labels H G g c t ∘ upstream c T) w)) (fun w => mask U w.2 (.U t i)) c.baseLaw at hi
  simpa only [hl, hs, mask, U, Set.mem_singleton_iff, ite_true] using hi

/-- The actual marginal experiment is the core channel driven by the
joint label law of this row. Its noise is independent of every label. -/
theorem row_output (a : Fin k) (i : Fin k) :
    H.labelOutput (labelLaw H G g c a) (encoder G c a) i =
      c.baseLaw.map (fun w => (labels H G g c a w i, coreOut H G g c a i w)) := by
  let Z := fun w : c.Base => w.2 (.U a i)
  have hz : Measurable Z := (measurable_pi_apply (Node.U a i)).comp measurable_snd
  have hz' : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (Node.U a i)).comp measurePreserving_snd).map_eq
  have hi : IndepFun (labels H G g c a) Z c.baseLaw :=
    (fresh_U H G g c a i).comp measurable_snd measurable_id
  have hl := measurable_labels H G g c a
  let output := fun x : (Fin k → Label n) × Space n =>
    (x.1 i, H.signal (fun t => encoder G c a t (x.1 t)) i + x.2)
  have hm : Measurable output := by
    refine ((measurable_pi_apply i).comp measurable_fst).prodMk ?_
    exact (Finset.measurable_fun_sum _ fun t _ =>
      ((measurable_encoder G c a t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (H.gain i t : ℝ)).add measurable_snd
  change ((c.baseLaw.map (labels H G g c a)).prod (stdGaussian (Space n))).map output = _
  rw [← hz', ← hi.map_prod_eq_prod_map_map hl.aemeasurable hz.aemeasurable,
    Measure.map_map hm (hl.prodMk hz)]
  simp only [output, Function.comp_def, encoder_eq_transmit, coreOut, Z]

theorem row_info (a : Fin k) (i : Fin k) :
    H.info (labelLaw H G g c a) (encoder G c a) i =
      info c.baseLaw (fun w => labels H G g c a w i) (coreOut H G g c a i) := by
  have hl : Measurable (fun w => labels H G g c a w i) :=
    (measurable_pi_apply i).comp (measurable_labels H G g c a)
  have hv := measurable_coreOut H G g c a i
  simp only [ScalarIC.info, row_output, Measure.fst_map_prodMk hl hv,
    Measure.snd_map_prodMk hl hv, info]


section Groups

variable (q : Obs k k → ℝ) (hn : 0 < (n : ℝ)) (hf : FiniteTC H G g c)
local notation "P" => KL.profile (law H G g c) q hn hf

theorem project_info {X Y : Set (Obs k k)} (hd : Disjoint X Y) :
    (P).info X Y =
      (info c.baseLaw (project H G g c X) (project H G g c Y)).toReal / n := by
  rw [KL.profile_info _ _ hn hf hd]
  unfold info law
  rw [Measure.map_map ((KL.measurable_pick _).prodMk (KL.measurable_pick _))
      (measurable_observations H G g c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H G g c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H G g c)]
  rfl

include hf in
theorem finite_project_info {X Y : Set (Obs k k)} (hd : Disjoint X Y) :
    info c.baseLaw (project H G g c X) (project H G g c Y) ≠ ∞ := by
  have h := KL.info_finite (law H G g c) hf hd
  unfold info law at h
  rw [Measure.map_map ((KL.measurable_pick _).prodMk (KL.measurable_pick _))
      (measurable_observations H G g c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H G g c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H G g c)] at h
  exact h

private theorem process {Ω A B X Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → A} {v : Ω → B} {r : A → X} {s : B → Y}
    (hu : Measurable u) (hv : Measurable v) (hr : Measurable r) (hs : Measurable s) :
    info μ (r ∘ u) (s ∘ v) ≤ info μ u v := by
  have h := klDiv_map_le (μ.map fun w => (u w, v w)) ((μ.map u).prod (μ.map v)) (hr.prodMap hs)
  rw [Measure.map_map (hr.prodMap hs) (hu.prodMk hv),
    ← Measure.map_prod_map _ _ hr hs, Measure.map_map hr hu, Measure.map_map hs hv] at h
  exact h

theorem labelTC (a : Fin k) :
    ScalarIC.totalCorrelation (labelLaw H G g c a) = KL.tc (law H G g c) (row a) := by
  rw [← KL.rowTC_eq]
  have hm : Measurable (fun (x : Obs k k → Label n) i => x (.a a i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold law
  rw [Measure.map_map hm (measurable_observations H G g c)]
  rfl

/-- Conditional independence in a row follows from the receiver's own
fresh noise and the fact that its signal uses only that row's labels. -/
theorem row_markov (a : Fin k) (i : Fin k) :
    (P).info (row a ∪ V a i) Accounting.side = (P).info (row a) Accounting.side := by
  let X := Accounting.row a ∪ V a i
  let Y : Set (Obs k k) := Accounting.side
  have hd : Disjoint X Y := by
    simp [X, Y, row, A, V, Accounting.side, J, col, B, Set.disjoint_left]
  have hs : row a ⊆ X := Set.subset_union_left
  apply le_antisymm _ ((P).info_mono_left hs hd)
  rw [(P).info_comm, (P).info_comm (row a), project_info H G g c q hn hf hd.symm,
    project_info H G g c q hn hf (hd.mono_left hs).symm]
  apply div_le_div_of_nonneg_right _ hn.le
  apply ENNReal.toReal_mono (finite_project_info H G g c hf (hd.mono_left hs).symm)
  let extend := fun x : (Fin k → Label n) × Space n => fun o : X =>
    match o.val with
    | .a _ t => x.1 t
    | _ => (H.signal (fun t => encoder G c a t (x.1 t)) i + x.2, 0, 0)
  have he : Measurable extend := by
    have hm : Measurable (fun x : (Fin k → Label n) × Space n =>
        (H.signal (fun t => encoder G c a t (x.1 t)) i + x.2, (0 : Space n), (0 : Space n))) :=
      ((Finset.measurable_fun_sum _ fun t _ =>
        ((measurable_encoder G c a t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (H.gain i t : ℝ)).add measurable_snd).prodMk measurable_const
    apply Measurable.of_eval
    rintro ⟨o, ho⟩
    cases o <;> first | exact hm | exact (measurable_pi_apply _).comp measurable_fst
  have he' : (fun w : c.Base => extend (labels H G g c a w, w.2 (.U a i))) =
      project H G g c X := by
    funext w o
    rcases o with ⟨o, ho⟩
    simp only [X, row, A, V, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at ho
    rcases ho with ⟨t, rfl⟩ | rfl
    · rfl
    · simp only [extend, encoder_eq_transmit]
      rfl
  have h := info_noise (measurable_project H G g c Y) (measurable_labels H G g c a)
    ((measurable_pi_apply (Node.U a i)).comp measurable_snd) (fresh_U H G g c a i) he
  simp only [Function.comp_apply] at h
  rw [he'] at h
  let read : (row (k := k) a → Label n) → Fin k → Label n :=
    fun x t => x ⟨.a a t, Set.mem_iUnion.mpr ⟨t, rfl⟩⟩
  have hr : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  exact h.trans (KL.info_map_le c.baseLaw (measurable_project H G g c Y)
    (measurable_project H G g c (row a)) hr)

/-- Singleton projections only relabel the Gaussian experiment. -/
private theorem single_info (t i : Fin k) :
    info c.baseLaw (project H G g c (A t i)) (project H G g c (V t i)) =
      info c.baseLaw (fun w => labels H G g c t w i) (coreOut H G g c t i) := by
  let r : Label n → A t i → Label n := fun x _ => x
  let s : Space n → V t i → Label n := fun y _ => (y, 0, 0)
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_id
  have hs : Measurable s := Measurable.of_eval fun _ => measurable_id.prodMk measurable_const
  have ha : project H G g c (A t i) = r ∘ (fun w => labels H G g c t w i) := by
    funext w x
    rcases x with ⟨x, hx⟩
    obtain rfl : x = .a t i := hx
    rfl
  have hv : project H G g c (V t i) = s ∘ coreOut H G g c t i := by
    funext w x
    rcases x with ⟨x, hx⟩
    obtain rfl : x = .v t i := hx
    rfl
  apply le_antisymm
  · rw [ha, hv]
    exact process ((measurable_pi_apply i).comp (measurable_labels H G g c t))
      (measurable_coreOut H G g c t i) hr hs
  · let r' : (A t i → Label n) → Label n := fun x => x ⟨.a t i, rfl⟩
    let s' : (V t i → Label n) → Space n := fun x => (x ⟨.v t i, rfl⟩).1
    have hr' : Measurable r' := measurable_pi_apply _
    have hs' : Measurable s' := (measurable_pi_apply _).fst
    have hA : (fun w => labels H G g c t w i) = r' ∘ project H G g c (A t i) := rfl
    have hV : coreOut H G g c t i = s' ∘ project H G g c (V t i) := rfl
    rw [hA, hV]
    exact process (measurable_project H G g c (A t i)) (measurable_project H G g c (V t i)) hr' hs'

def row_witness (hUnit : ∀ i, H.power i = 1) (hp : (N).average c) (t : Fin k) :
    RowWitness H n P t where
  labels := fun _ => Label n
  measurableLabels := fun _ => inferInstance
  standardLabels := fun _ => inferInstance
  law := labelLaw H G g c t
  probabilityLaw := labelLaw_probability H G g c t
  encoder := encoder G c t
  measurableEncoder := measurable_encoder G c t
  average := row_average H G g c hUnit hp t
  finiteTC := by
    rw [labelTC]
    exact KL.tc_finite (law H G g c) hf (row t)
  info_eq := by
    intro i
    rw [project_info H G g c q hn hf (by simp [A, V]), row_info, single_info]
  rowTC_eq := by rw [KL.profile_rowTC, KL.rate, labelTC]

end Groups

set_option maxHeartbeats 1500000 in
/-- Both local transmissions use the two gate observations and their own
receiver noises, which are retained in the B label. -/
theorem pair_processing (t i : Fin k) :
    ∃ f : ((A t i ∪ B t i : Set (Obs k k)) → Label n) → Space n × Space n, Measurable f ∧
      (fun w => (tx (.H t i) w, tx (.L t i) w)) = f ∘ project H G g c (A t i ∪ B t i) := by
  let X := A t i ∪ B t i
  let a : X := ⟨.a t i, Or.inl rfl⟩
  let b : X := ⟨.b t i, Or.inr rfl⟩
  let signal := fun x : X → Label n =>
    (G.AtoHL t i : ℝ) • c.relay (.A t i) (x a).1 +
      (G.BtoHL t i : ℝ) • c.relay (.B t i) (x b).1
  let f := fun x : X → Label n =>
    (c.relay (.H t i) (signal x + (x b).2.1), c.relay (.L t i) (signal x + (x b).2.2))
  have ha : Measurable (fun x : X → Label n => x a) := measurable_pi_apply a
  have hb : Measurable (fun x : X → Label n => x b) := measurable_pi_apply b
  have hs : Measurable signal :=
    (((c.measurable_relay (.A t i)).comp ha.fst).const_smul (G.AtoHL t i : ℝ)).add
      (((c.measurable_relay (.B t i)).comp hb.fst).const_smul (G.BtoHL t i : ℝ))
  have hm : Measurable f :=
    ((c.measurable_relay (.H t i)).comp (hs.add hb.snd.fst)).prodMk
      ((c.measurable_relay (.L t i)).comp (hs.add hb.snd.snd))
  refine ⟨f, hm, ?_⟩
  funext w
  simp only [Function.comp_apply, f, signal]
  rw [RelayChannel.transmit_eq N c (.H t i), RelayChannel.transmit_eq N c (.L t i),
    Wiring.observed_H, Wiring.observed_L]
  dsimp only
  rw [RelayChannel.transmit_eq N c (.A t i), RelayChannel.transmit_eq N c (.B t i)]
  rfl

set_option maxHeartbeats 1500000 in
/-- U uses its core output together with W, J, and the other B labels in
its column. W and J can both be recovered from the common vertex. -/
theorem U_processing (t i : Fin k) :
    ∃ f : ((V t i ∪ W t i : Set (Obs k k)) → Label n) → Space n, Measurable f ∧
      tx (.U t i) = f ∘ project H G g c (V t i ∪ W t i) := by
  let X := V t i ∪ W t i
  let v : X := ⟨.v t i, Or.inl rfl⟩
  let j : X := ⟨.j, Or.inr (Or.inl rfl)⟩
  let b (s : Fin k) (hs : s ∈ Finset.univ.erase t) : X :=
    ⟨.b s i, Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, rfl⟩⟩))⟩
  let readW := fun x : X → Label n => c.relay .W (x j).1
  let readJ := fun x : X → Label n => c.relay .J ((G.WtoJ : ℝ) • readW x + (x j).2.2)
  let readB := fun (s : Fin k) (x : X → Label n) =>
    c.relay (.B s i) (if hs : s ∈ Finset.univ.erase t then (x (b s hs)).1 else 0)
  let f := fun x : X → Label n => c.relay (.U t i)
    ((x v).1 + ((G.WtoU t i : ℝ) • readW x + ((G.JtoU t i : ℝ) • readJ x +
      ∑ s ∈ Finset.univ.erase t, (G.BtoU t i s : ℝ) • readB s x)))
  have hw : Measurable readW := (c.measurable_relay .W).comp (measurable_pi_apply j).fst
  have hj : Measurable readJ :=
    (c.measurable_relay .J).comp ((hw.const_smul (G.WtoJ : ℝ)).add (measurable_pi_apply j).snd.snd)
  have hb (s : Fin k) (hs : s ∈ Finset.univ.erase t) : Measurable (readB s) := by
    unfold readB
    simp only [dite_eq_left hs]
    exact (c.measurable_relay (.B s i)).comp (measurable_pi_apply (b s hs)).fst
  have hsum : Measurable (fun x : X → Label n =>
      ∑ s ∈ Finset.univ.erase t, (G.BtoU t i s : ℝ) • readB s x) :=
    Finset.measurable_fun_sum _ fun s hs => (hb s hs).const_smul (G.BtoU t i s : ℝ)
  have hf : Measurable f :=
    (c.measurable_relay (.U t i)).comp ((measurable_pi_apply v).fst.add
      ((hw.const_smul (G.WtoU t i : ℝ)).add ((hj.const_smul (G.JtoU t i : ℝ)).add hsum)))
  refine ⟨f, hf, ?_⟩
  funext w
  have hW : readW (project H G g c X w) = tx .W w :=
    (RelayChannel.transmit_eq N c .W w).symm
  have hJ : readJ (project H G g c X w) = tx .J w := by
    unfold readJ
    rw [hW, RelayChannel.transmit_eq N c .J, Wiring.observed_J]
    apply congrArg (c.relay .J)
    change (G.WtoJ : ℝ) • tx .W w + residualJ H G g c w =
      (G.l : ℝ) • tx .X w + (G.WtoJ : ℝ) • tx .W w + w.2 .J
    unfold residualJ scale
    abel
  have hB (s : Fin k) (hs : s ∈ Finset.univ.erase t) :
      readB s (project H G g c X w) = tx (.B s i) w := by
    unfold readB
    rw [dite_eq_left hs, RelayChannel.transmit_eq N c (.B s i)]
    rfl
  have hsum_eq :
      (∑ s ∈ Finset.univ.erase t, (G.BtoU t i s : ℝ) • readB s (project H G g c X w)) =
        ∑ s ∈ Finset.univ.erase t, (G.BtoU t i s : ℝ) • tx (.B s i) w := by
    exact Finset.sum_congr rfl fun s hs => congrArg ((G.BtoU t i s : ℝ) • ·) (hB s hs)
  rw [RelayChannel.transmit_eq N c (.U t i), Wiring.observed_U]
  simp only [Function.comp_apply, f]
  rw [hJ, hW, hsum_eq]
  apply congrArg (c.relay (.U t i))
  change H.signal (fun a => tx (.E t a) w) i + Wiring.side G (fun u => tx u w) t i +
      w.2 (.U t i) = coreOut H G g c t i w + _
  rw [coreOut, add_right_comm]
  rfl

set_option maxHeartbeats 1500000 in
theorem cell_processing (t i : Fin k) :
    info c.baseLaw (scale (G.dg : ℝ) (tx (.H t i))) (scale (G.dg : ℝ) (tx (.U t i))) ≤
      info c.baseLaw (project H G g c (A t i ∪ B t i)) (project H G g c (V t i ∪ W t i)) := by
  obtain ⟨f, hf, he⟩ := pair_processing H G g c t i
  obtain ⟨r, hr, hU⟩ := U_processing H G g c t i
  let l := fun x => (f x).1
  have hH : tx (.H t i) = l ∘ project H G g c (A t i ∪ B t i) := by
    funext w
    exact congrArg Prod.fst (congrFun he w)
  have hleft : scale (G.dg : ℝ) (tx (.H t i)) =
      (fun x => (G.dg : ℝ) • l x) ∘ project H G g c (A t i ∪ B t i) := by
    rw [hH]
    rfl
  have hright : scale (G.dg : ℝ) (tx (.U t i)) =
      (fun x => (G.dg : ℝ) • r x) ∘ project H G g c (V t i ∪ W t i) := by
    rw [hU]
    rfl
  rw [hleft, hright]
  exact process (measurable_project H G g c (A t i ∪ B t i))
    (measurable_project H G g c (V t i ∪ W t i))
    (hf.fst.const_smul (G.dg : ℝ)) (hr.const_smul (G.dg : ℝ))

theorem cell_data (q : Obs k k → ℝ) (hn : 0 < (n : ℝ)) (hf : FiniteTC H G g c) (t i : Fin k) :
    info c.baseLaw (scale (G.dg : ℝ) (tx (.H t i))) (scale (G.dg : ℝ) (tx (.U t i))) ≠ ∞ ∧
      (info c.baseLaw (scale (G.dg : ℝ) (tx (.H t i)))
        (scale (G.dg : ℝ) (tx (.U t i)))).toReal / n ≤
          (KL.profile (law H G g c) q hn hf).info (A t i ∪ B t i) (V t i ∪ W t i) := by
  have hd : Disjoint (A t i ∪ B t i) (V t i ∪ W t i) := by
    simp [A, B, V, W, J, Set.disjoint_left]
    grind
  have hfin := finite_project_info H G g c hf hd
  have hle := cell_processing H G g c t i
  refine ⟨ne_top_of_le_ne_top hfin hle, ?_⟩
  rw [project_info H G g c q hn hf hd]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hle) hn.le

end Networks.Exact.Phys
