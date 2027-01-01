import Networks.Inverse
import Networks.Lower
import Networks.RelayFinite

/-!
Transfer from an interference channel with a dependence estimate to a
single-message scalar relay network. All rates are in nats per use.

The converse allows arbitrary strictly causal relay maps with expected
power bounds. The rate formula also requires a matching core rate vector
and the local coding witnesses of LowerInput for the chosen rational gains.
-/

noncomputable section

namespace Networks.Parity

open Letters.Channel (Space)
open Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {m k n : ℕ} (H : ScalarIC (Fin k)) (aux : Gains m (Fin k))

variable (c : RelayCode (Node m (Fin k)) n)
local notation "N" => physical H aux

open Accounting

section Row

open RelayChannel in
private theorem fresh_U (a : Fin m) (i : Fin k) :
    IndepFun (fun w => (project H aux c Accounting.side w, labels H aux c a w))
      (fun w => w.2 (.U a i)) c.baseLaw := by
  let T : Set (Node m (Fin k)) := {v | level v ≤ 2}
  let U : Set (Node m (Fin k)) := {.U a i}
  have hd : Disjoint T U := by simp [T, U, level]
  have hi := (upstream_indep c hd).comp
    ((measurable_project H aux c Accounting.side).prodMk (measurable_labels H aux c a))
    (measurable_pi_apply (Node.U a i))
  have hs : project H aux c Accounting.side ∘ upstream c T =
      project H aux c Accounting.side := by
    funext w o
    rcases o with ⟨o, ho⟩
    simp only [Accounting.side, J, col, B, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion] at ho
    rcases ho with rfl | ⟨j, b, rfl⟩ <;>
      simp [project, KL.pick, observations, physical, observed_J, observed_B,
        transmit_eq, observed_rootB, observed_rootX, observed_rootY, upstream, mask, T, level]
  have hl : labels H aux c a ∘ upstream c T = labels H aux c a := by
    funext w j
    simp [labels, physical, observed_A, transmit_eq, observed_rootA, upstream, mask, T, level]
  change IndepFun (fun w => ((project H aux c Accounting.side ∘ upstream c T) w,
    (labels H aux c a ∘ upstream c T) w)) (fun w => mask U w.2 (.U a i)) c.baseLaw at hi
  simpa only [hl, hs, mask, U, Set.mem_singleton_iff, ite_true] using hi

/-- The actual marginal experiment is the core channel driven by the
joint label law of this row. Its noise is independent of every label. -/
theorem row_output (a : Fin m) (i : Fin k) :
    H.labelOutput (labelLaw H aux c a) (encoder aux c a) i =
      c.baseLaw.map (fun w => (labels H aux c a w i, coreOut H aux c a i w)) := by
  let Z := fun w : c.Base => w.2 (.U a i)
  have hz : Measurable Z := (measurable_pi_apply (Node.U a i)).comp measurable_snd
  have hz' : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (Node.U a i)).comp measurePreserving_snd).map_eq
  have hi : IndepFun (labels H aux c a) Z c.baseLaw :=
    (fresh_U H aux c a i).comp measurable_snd measurable_id
  have hl := measurable_labels H aux c a
  let output := fun x : (Fin k → Label n) × Space n =>
    (x.1 i, H.signal (fun t => encoder aux c a t (x.1 t)) i + x.2)
  have hm : Measurable output := by
    refine ((measurable_pi_apply i).comp measurable_fst).prodMk ?_
    exact (Finset.measurable_fun_sum _ fun t _ =>
      ((measurable_encoder aux c a t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (H.gain i t : ℝ)).add measurable_snd
  change ((c.baseLaw.map (labels H aux c a)).prod (stdGaussian (Space n))).map output = _
  rw [← hz', ← hi.map_prod_eq_prod_map_map hl.aemeasurable hz.aemeasurable,
    Measure.map_map hm (hl.prodMk hz)]
  simp only [output, Function.comp_def, encoder_eq_transmit, coreOut, Z]

theorem row_info (a : Fin m) (i : Fin k) :
    H.info (labelLaw H aux c a) (encoder aux c a) i =
      info c.baseLaw (fun w => labels H aux c a w i) (coreOut H aux c a i) := by
  have hl : Measurable (fun w => labels H aux c a w i) :=
    (measurable_pi_apply i).comp (measurable_labels H aux c a)
  have hv := measurable_coreOut H aux c a i
  simp only [ScalarIC.info, row_output, Measure.fst_map_prodMk hl hv,
    Measure.snd_map_prodMk hl hv, info]

end Row

section Groups

/-- Finiteness of the joint dependence cost of all observations. -/
abbrev FiniteTC : Prop := klDiv (law H aux c) (KL.product (law H aux c)) ≠ ∞

variable (q : Obs m k → ℝ) (hn : 0 < (n : ℝ)) (hf : FiniteTC H aux c)
local notation "P" => KL.profile (law H aux c) q hn hf

theorem project_info {X Y : Set (Obs m k)} (hd : Disjoint X Y) :
    (P).info X Y =
      (info c.baseLaw (project H aux c X) (project H aux c Y)).toReal / n := by
  rw [KL.profile_info _ _ hn hf hd]
  unfold info law
  rw [Measure.map_map ((KL.measurable_pick _).prodMk (KL.measurable_pick _))
      (measurable_observations H aux c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H aux c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H aux c)]
  rfl

include hf in
theorem finite_project_info {X Y : Set (Obs m k)} (hd : Disjoint X Y) :
    info c.baseLaw (project H aux c X) (project H aux c Y) ≠ ∞ := by
  have h := KL.info_finite (law H aux c) hf hd
  unfold info law at h
  rw [Measure.map_map ((KL.measurable_pick _).prodMk (KL.measurable_pick _))
      (measurable_observations H aux c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H aux c),
    Measure.map_map (KL.measurable_pick _) (measurable_observations H aux c)] at h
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

theorem labelTC (a : Fin m) :
    ScalarIC.totalCorrelation (labelLaw H aux c a) = KL.tc (law H aux c) (row a) := by
  rw [← KL.rowTC_eq]
  have hm : Measurable (fun (x : Obs m k → Label n) i => x (.a a i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  unfold law
  rw [Measure.map_map hm (measurable_observations H aux c)]
  rfl

private theorem single_info (a : Fin m) (i : Fin k) :
    info c.baseLaw (project H aux c (A a i)) (project H aux c (V a i)) ≤
      H.info (labelLaw H aux c a) (encoder aux c a) i := by
  rw [row_info]
  let r : Label n → A a i → Label n := fun x _ => x
  let s : Space n → V a i → Label n := fun y _ => (y, 0)
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_id
  have hs : Measurable s := Measurable.of_eval fun _ => measurable_id.prodMk measurable_const
  have he : project H aux c (A a i) = r ∘ (fun w => labels H aux c a w i) := by
    funext w x
    rcases x with ⟨x, hx⟩
    obtain rfl : x = .a a i := hx
    rfl
  have he' : project H aux c (V a i) = s ∘ coreOut H aux c a i := by
    funext w x
    rcases x with ⟨x, hx⟩
    obtain rfl : x = .v a i := hx
    rfl
  rw [he, he']
  exact process ((measurable_pi_apply i).comp (measurable_labels H aux c a))
    (measurable_coreOut H aux c a i) hr hs

/-- Each row incurs exactly its own dependence cost. No term for common
side information or for the other rows enters this estimate. -/
theorem row_bound {C K : ℝ} (hUnit : ∀ i, H.power i = 1) (hp : (N).average c)
    (hprice : H.DependencePrice C K) (a : Fin m) :
    (∑ i, (P).info (A a i) (V a i)) ≤ C + K * rowTC P a := by
  have ht := KL.tc_finite (law H aux c) hf (row a)
  rw [← labelTC] at ht
  have hn' : 0 < n := by exact_mod_cast hn
  have hm := measurable_encoder aux c a
  have he := row_average H aux c hUnit hp a
  have hi := hprice.real hn' _ _ hm he ht
  have hfini : ∀ i, H.info (labelLaw H aux c a) (encoder aux c a) i ≠ ∞ := by
    intro i
    have hu := hprice.2.2 hn' _ _ hm he
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht⟩)
      ((Finset.single_le_sum (f := H.info (labelLaw H aux c a) (encoder aux c a))
        (fun _ _ => bot_le) (Finset.mem_univ i)).trans hu)
  have hle (i : Fin k) : (P).info (A a i) (V a i) ≤
      (H.info (labelLaw H aux c a) (encoder aux c a) i).toReal / n := by
    rw [project_info _ _ _ _ _ _ (by simp [A, V])]
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (hfini i) (single_info H aux c a i)) hn.le
  refine (Finset.sum_le_sum (fun i _ => hle i)).trans ?_
  rw [← Finset.sum_div, KL.profile_rowTC, KL.rate, ← labelTC]
  apply (div_le_div_of_nonneg_right hi hn.le).trans_eq
  field_simp

set_option maxHeartbeats 800000 in
/-- The two coherent transmitters are deterministic functions of the
observation groups assigned to their cell. The side input to U omits
that cell's own B observation. -/
theorem cell_processing (a : Fin m) (i : Fin k) :
    info c.baseLaw ((N).transmit c (.H a i)) ((N).transmit c (.U a i)) ≤
      info c.baseLaw (project H aux c (A a i ∪ B a i)) (project H aux c (V a i ∪ W a i)) := by
  let Lft := A a i ∪ B a i
  let Rgt := V a i ∪ W a i
  let lA : Lft := ⟨.a a i, Or.inl rfl⟩
  let lB : Lft := ⟨.b a i, Or.inr rfl⟩
  let rV : Rgt := ⟨.v a i, Or.inl rfl⟩
  let rJ : Rgt := ⟨.j, Or.inr (Or.inl rfl)⟩
  let rB (b : Fin m) (hb : b ∈ Finset.univ.erase a) : Rgt :=
    ⟨.b b i, Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, rfl⟩⟩))⟩
  let left := fun x : Lft → Label n => c.relay (.H a i)
    ((aux.AtoHL a i : ℝ) • c.relay (.A a i) (x lA).1 +
      (aux.BtoHL a i : ℝ) • c.relay (.B a i) (x lB).1 + (x lB).2)
  let right := fun y : Rgt → Label n => c.relay (.U a i)
    ((y rV).1 + ((aux.JtoU a i : ℝ) • c.relay .J (y rJ).1 +
      ∑ b ∈ Finset.univ.erase a, (aux.BtoU a i b : ℝ) • c.relay (.B b i)
        (if hb : b ∈ Finset.univ.erase a then (y (rB b hb)).1 else 0)))
  have ht := c.measurable_relay
  have hl : Measurable left := by unfold left; fun_prop
  have hr : Measurable right := by
    refine (ht _).comp (Measurable.add (measurable_pi_apply rV).fst (Measurable.add
      (((ht .J).comp (measurable_pi_apply rJ).fst).const_smul (aux.JtoU a i : ℝ)) ?_))
    apply Finset.measurable_fun_sum
    intro b hb
    simp only [dite_eq_left hb]
    fun_prop
  have hx : (N).transmit c (.H a i) = left ∘ project H aux c Lft := by
    funext w
    simp only [physical, RelayChannel.transmit_eq, observed_H]
    rfl
  have hy : (N).transmit c (.U a i) = right ∘ project H aux c Rgt := by
    funext w
    unfold physical
    rw [RelayChannel.transmit_eq, observed_U]
    simp only [Function.comp_apply, right, side]
    apply congrArg (c.relay (.U a i))
    apply congrArg (fun z => coreOut H aux c a i w + z)
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [RelayChannel.transmit_eq]
      rfl
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [dite_eq_left hb, RelayChannel.transmit_eq]
    rfl
  rw [hx, hy]
  exact process (measurable_project H aux c _) (measurable_project H aux c _) hl hr

theorem txPower (hp : (N).average c) (u : Node m (Fin k)) :
    wordPower c.baseLaw n ((N).transmit c u) ≤ 1 := by
  by_cases hn' : 0 < (n : ℝ)
  · exact (div_le_iff₀ hn').mpr (by simpa using (hp.2 u).2)
  · simp [wordPower, le_antisymm (not_lt.mp hn') (Nat.cast_nonneg n)]

theorem cell_bound (hp : (N).average c) (a : Fin m) (i : Fin k) :
    d - 5 * (d - coherentOutputGain c.baseLaw ((N).transmit c (.H a i))
      ((N).transmit c (.U a i))) ≤ (P).info (A a i ∪ B a i) (V a i ∪ W a i) := by
  have hd : Disjoint (A a i ∪ B a i) (V a i ∪ W a i) := by
    simp [A, B, V, W, J, Set.disjoint_left]
    grind
  have hfin := finite_project_info H aux c hf hd
  have hb := cell_processing H aux c a i
  rw [project_info _ _ _ _ _ _ hd]
  exact coherentCellGaussianBound_of_info (by exact_mod_cast hn)
    ((N).measurable_transmit c _) ((N).measurable_transmit c _)
    (hp.2 _).1 (hp.2 _).1 (txPower H aux c hp _) (txPower H aux c hp _)
    (ne_top_of_le_ne_top hfin hb)
    (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hb) hn.le)

/-- Conditional independence in a row follows from the receiver's own
fresh noise and the fact that its signal uses only that row's labels. -/
theorem row_markov (a : Fin m) (i : Fin k) :
    (P).info (row a ∪ V a i) Accounting.side = (P).info (row a) Accounting.side := by
  let X := Accounting.row a ∪ V a i
  let Y : Set (Obs m k) := Accounting.side
  have hd : Disjoint X Y := by
    simp [X, Y, row, A, V, Accounting.side, J, col, B, Set.disjoint_left]
  have hs : row a ⊆ X := Set.subset_union_left
  apply le_antisymm _ ((P).info_mono_left hs hd)
  rw [(P).info_comm, (P).info_comm (row a), project_info H aux c q hn hf hd.symm,
    project_info H aux c q hn hf (hd.mono_left hs).symm]
  apply div_le_div_of_nonneg_right _ hn.le
  apply ENNReal.toReal_mono (finite_project_info H aux c hf (hd.mono_left hs).symm)
  let extend := fun x : (Fin k → Label n) × Space n => fun o : X =>
    match o.val with
    | .a _ t => x.1 t
    | _ => (H.signal (fun t => encoder aux c a t (x.1 t)) i + x.2, 0)
  have he : Measurable extend := by
    have hm : Measurable (fun x : (Fin k → Label n) × Space n =>
        (H.signal (fun t => encoder aux c a t (x.1 t)) i + x.2, (0 : Space n))) :=
      ((Finset.measurable_fun_sum _ fun t _ =>
        ((measurable_encoder aux c a t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (H.gain i t : ℝ)).add measurable_snd).prodMk measurable_const
    apply Measurable.of_eval
    rintro ⟨o, ho⟩
    cases o <;> first | exact hm | exact (measurable_pi_apply _).comp measurable_fst
  have he' : (fun w : c.Base => extend (labels H aux c a w, w.2 (.U a i))) =
      project H aux c X := by
    funext w o
    rcases o with ⟨o, ho⟩
    simp only [X, row, A, V, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff] at ho
    rcases ho with ⟨t, rfl⟩ | rfl
    · rfl
    · simp only [extend, encoder_eq_transmit]
      rfl
  have h := info_noise (measurable_project H aux c Y) (measurable_labels H aux c a)
    ((measurable_pi_apply (Node.U a i)).comp measurable_snd) (fresh_U H aux c a i) he
  simp only [Function.comp_apply] at h
  rw [he'] at h
  let read : (row (k := k) a → Label n) → Fin k → Label n :=
    fun x t => x ⟨.a a t, Set.mem_iUnion.mpr ⟨t, rfl⟩⟩
  have hr : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  exact h.trans (KL.info_map_le c.baseLaw (measurable_project H aux c Y)
    (measurable_project H aux c (row a)) hr)
end Groups

section Converse

variable {C K : ℝ}

/-- The two physical cuts and all row and cell estimates hold in one
common entropy profile. Its total correlation terms come from the joint
law of this particular code, with no restriction on dependence across uses. -/
theorem physical_inputs (hn : 0 < (n : ℝ)) (hf : FiniteTC H aux c)
    (hp : (N).average c) (hUnit : ∀ i, H.power i = 1) (hprice : H.DependencePrice C K) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, Inputs (KL.profile (law H aux c) (marginal H aux c) hn hf)
      d C K (j k p) (f p) ((N).messageInfo c / n) := by
  have hn' : 0 < n := by exact_mod_cast hn
  obtain ⟨p, hp', ha, hb, hj, hz, hl, hd⟩ := power_bounds H aux c hn' hp
  let q := marginal H aux c
  have : IsProbabilityMeasure (c.baseLaw.map (observations H aux c)) :=
    law_probability H aux c
  have hg := KL.cut_bound c.baseLaw (RelayChannel.measurable_upstream c gateUpstream)
    (measurable_observations H aux c) (gates ∪ Z) (gate_fresh H aux c) q hn hf
    (gate_marginals H aux c hn' hp)
  have ht := KL.cut_bound c.baseLaw (RelayChannel.measurable_upstream c destUpstream)
    (measurable_observations H aux c) (dest ∪ Z) (dest_fresh H aux c) q hn hf
    (dest_marginals H aux c hn' hp)
  refine ⟨p, hp', ⟨(div_le_div_of_nonneg_right (gate_message H aux c hg.1) hn.le).trans_eq hg.2,
    (div_le_div_of_nonneg_right (dest_message H aux c ht.1) hn.le).trans_eq ht.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, row_markov H aux c q hn hf,
    row_bound H aux c q hn hf hUnit hp hprice⟩⟩
  · simpa only [A, KL.profile_singleton] using ha
  · simpa only [B, KL.profile_singleton] using hb
  · simpa only [J, KL.profile_singleton] using hj
  · simpa only [Z, KL.profile_singleton] using hz
  · simpa only [L, KL.profile_singleton] using hl
  · intro a i
    rw [D, KL.profile_singleton, hd]
    exact coherentOutputGain_le hn' ((N).measurable_transmit c _) ((N).measurable_transmit c _)
      (hp.2 _).1 (hp.2 _).1 (txPower H aux c hp _) (txPower H aux c hp _)
  · intro a i
    rw [D, KL.profile_singleton, hd]
    exact cell_bound H aux c q hn hf hp a i

/-- The two root power budgets give a feasible parity power for each
code separately. This bound needs no local coding witnesses. -/
theorem message_envelope (hn : 0 < n) (hp : (N).average c)
    (hUnit : ∀ i, H.power i = 1) (hprice : H.DependencePrice C K)
    (hk : k ≤ m) (hK : K ≤ (m : ℝ)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, (N).messageInfo c / n ≤ envelope m k C p := by
  obtain ⟨p, hpower, h⟩ :=
    physical_inputs H aux c (by exact_mod_cast hn) (finiteTC H aux c hn hp) hp hUnit hprice
  obtain ⟨hδ, h3, h4, h6⟩ := three_bounds h hk hK
  refine ⟨p, hpower, ?_⟩
  simpa only [sub_add_cancel] using
    eliminate (m := m) (k := k) (p := p) (C := C) hδ h3 h4 h6

/-- Per-use bound on information delivered by one arbitrary code. -/
theorem message_bound (hn : 0 < n) (hp : (N).average c)
    (hUnit : ∀ i, H.power i = 1) (hprice : H.DependencePrice C K)
    (hCd : C ≤ (k : ℝ) * d) (hm : 2 ≤ m) (hk : k ≤ m) (hK : K ≤ (m : ℝ)) :
    (N).messageInfo c / n ≤ value m k C := by
  obtain ⟨p, hpower, h⟩ := message_envelope H aux c hn hp hUnit hprice hk hK
  exact h.trans (envelope_le_value hm hprice.1 hCd hpower)

/-- The dependence estimate gives an upper bound for every choice of
auxiliary links. The intercept C need not be achievable on the core. -/
theorem relay_capacity_le (hUnit : ∀ i, H.power i = 1) (hprice : H.DependencePrice C K)
    (hCd : C ≤ (k : ℝ) * d) (hm : 2 ≤ m) (hk : k ≤ m) (hK : K ≤ (m : ℝ)) :
    (N).capacity ≤ (N).averageCapacity ∧ (N).averageCapacity ≤ value m k C := by
  have hb : ∀ r ∈ {r | (N).averageAchievable r}, r ≤ value m k C := fun _ h =>
    (N).averageAchievable_le (fun l hl x hp => ((N).fano_per_use x).trans
      (message_bound H aux x hl hp hUnit hprice hCd hm hk hK)) h
  have h0 := (N).zero_achievable
  exact ⟨csSup_le ⟨_, h0⟩ (fun _ h =>
    le_csSup ⟨_, hb⟩ ((N).averageAchievable_of_achievable h)),
    csSup_le ⟨_, (N).averageAchievable_of_achievable h0⟩ hb⟩

end Converse

section Transfer

variable (r : Fin k → ℝ) {K : ℝ} (hUnit : ∀ i, H.power i = 1)
  (hreg : r ∈ H.region) (hr : ∀ i, r i ≤ d) (hprice : H.DependencePrice (∑ i, r i) K)
  (hm : 2 ≤ m) (hk : k ≤ m) (hK : K ≤ (m : ℝ)) (hl : LowerInput H aux r)

private theorem sum_bound (hr : ∀ i, r i ≤ d) : ∑ i, r i ≤ (k : ℝ) * d := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)

include hUnit hreg hr hprice hm hk hK hl

/-- The same network has the claimed capacity under both power conventions.
The auxiliary gains are fixed before the accuracy and block length. -/
theorem relay_capacity :
    (N).capacity = value m k (∑ i, r i) ∧ (N).averageCapacity = value m k (∑ i, r i) := by
  refine (N).capacity_eq_of_bounds (lower H aux r (fun i => ⟨hreg.1 i, hr i⟩) hreg hUnit hl)
    (fun l h x hp => ?_)
  exact message_bound H aux x h hp hUnit hprice
    (sum_bound r hr) hm hk hK

/-- Computability of the individual relay capacity is equivalent to
computability of the ordinary independent-message core sum capacity. -/
theorem relay_computable_iff :
    (IsComputableReal (N).capacity ↔ IsComputableReal H.sumCapacity) ∧
    (IsComputableReal (N).averageCapacity ↔ IsComputableReal H.sumCapacity) := by
  obtain ⟨hc, ha⟩ := relay_capacity H aux r hUnit hreg hr hprice hm hk hK hl
  rw [hc, ha, H.sumCapacity_eq_of_price hreg hprice]
  exact ⟨value_computable_iff m k hprice.1 (sum_bound r hr),
    value_computable_iff m k hprice.1 (sum_bound r hr)⟩

/-- Noncomputability for one fixed rational, scalar, strictly causal
single-message network, conditional on the specified core and coding data. -/
theorem relay_not_computable (h : ¬ IsComputableReal (∑ i, r i)) :
    ¬ IsComputableReal (N).capacity ∧ ¬ IsComputableReal (N).averageCapacity := by
  obtain ⟨hc, ha⟩ := relay_computable_iff H aux r hUnit hreg hr hprice hm hk hK hl
  rw [H.sumCapacity_eq_of_price hreg hprice] at hc ha
  exact ⟨mt hc.mp h, mt ha.mp h⟩

end Transfer

end Networks.Parity

#print axioms Networks.Parity.message_envelope
#print axioms Networks.Parity.relay_capacity_le
#print axioms Networks.Parity.relay_capacity
#print axioms Networks.Parity.relay_computable_iff
#print axioms Networks.Parity.relay_not_computable
