import Networks.RelayFresh
import Networks.RelayPower
import Networks.CoreKL
import Networks.GapLocal
import Networks.GapModel

/-! Converse estimates for the one-gate-per-user scalar relay network.
Rates are in nats per channel use. -/

noncomputable section

namespace Networks.Gap

open MeasureTheory ProbabilityTheory InformationTheory
  Letters.Channel Letters.ScoreTest Letters.OutputDivergence Letters.Smoothed
open scoped ENNReal Classical

/-- The gate and coherent-receiver rate at gain `a`. -/
def gateRate (a : ℝ) : ℝ := Real.log (1 + a ^ 2) / 2

/-- The deficit from the cap controls the mismatch power after attenuation. -/
theorem mismatch_le_deficit {a p e g : ℝ} (ha : a ≤ 1) (ha0 : 0 ≤ a)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hpower : p + e ≤ a ^ 2)
    (hg : g ≤ Real.log (1 + p) / 2) :
    e / 4 ≤ gateRate a - g := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (1 + p) / (1 + a ^ 2) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hfrac : (1 + p) / (1 + a ^ 2) ≤ 1 - e / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg he (sub_nonneg.mpr ha2)]
  unfold gateRate
  linarith

/-- Conditional output entropy bounds and the information inequality
transfer the entropy deficit to the intended core information. -/
theorem cell_loss {a p e g left right I J : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 ≤ p) (he : 0 ≤ e) (hpower : p + e ≤ a ^ 2)
    (hg : g ≤ Real.log (1 + p) / 2)
    (hl : left ≤ Real.log (1 + e) / 2) (hr : right ≤ Real.log (1 + e) / 2)
    (hinfo : 0 ≤ I + left + right - g) (hdata : I ≤ J) :
    0 ≤ gateRate a - g ∧ gateRate a - 5 * (gateRate a - g) ≤ J := by
  have hm := mismatch_le_deficit ha.2 ha.1 hp he hpower hg
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + e by positivity)
  constructor <;> linarith

/-- Eliminate the two dependence penalties using the physical entrance
and destination cuts. `calibration` is the per-user target-rate backoff. -/
theorem cut_to_gap {R S C ε calibration k K T δ J : ℝ}
    (hK : 0 ≤ K) (hgate : R ≤ S - T) (hdest : R ≤ S - δ)
    (hcell : S - 5 * δ ≤ J) (hcore : J ≤ C - ε * k + K * T)
    (hcal : C - calibration * k ≤ S) :
    R ≤ S - (ε - calibration) * k / (K + 5) := by
  have hpos : 0 < K + 5 := by positivity
  have ht : K * T ≤ K * (S - R) := mul_le_mul_of_nonneg_left (by linarith) hK
  have h : (ε - calibration) * k ≤ (S - R) * (K + 5) := by linarith
  linarith [(div_le_iff₀ hpos).mpr h]

section Cell

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {a : ℝ} {H U : Ω → Space n}

omit [IsProbabilityMeasure μ] in
private theorem wordPower_smul (b : ℝ) (X : Ω → Space n) :
    wordPower μ n (fun w => b • X w) = b ^ 2 * wordPower μ n X := by
  unfold wordPower
  simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
  ring

private theorem conditional_right_le (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ)
    (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    coherentRightGain μ H U ≤ Real.log (1 + wordPower μ n (coherentMismatch H U)) / 2 := by
  have hM : Measurable (coherentMismatch H U) := by unfold coherentMismatch; fun_prop
  have iM := coherentMismatch_energy hH hU iH iU
  have hs : coherentSignal H U = fun w => coherentMismatch H U w + U w := by
    funext w
    unfold coherentSignal coherentMismatch
    module
  unfold coherentRightGain
  have ht := entropyGiven_translate (μ := μ) hU hM measurable_id
  simp only [id_eq] at ht
  rw [hs, ht]
  exact ((div_le_div_iff_of_pos_right (by positivity)).mpr
    (sub_le_sub_right (entropyGiven_le_entropy hU hM iM) _)).trans (gaussianSmoothedGain_le hn hM iM)

private theorem conditional_left_le (hn : 0 < n) (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ)
    (iU : Integrable (fun w => ‖U w‖ ^ 2) μ) :
    coherentLeftGain μ H U ≤ Real.log (1 + wordPower μ n (coherentMismatch H U)) / 2 := by
  have hs : coherentSignal H U = coherentSignal U H := by
    funext w
    simp [coherentSignal, add_comm]
  have hr : coherentMismatch U H = fun w => -coherentMismatch H U w := by
    funext w
    simp [coherentMismatch, ← smul_neg, neg_sub]
  have he := conditional_right_le hn hU hH iU iH
  unfold coherentLeftGain
  unfold coherentRightGain at he
  rwa [← hs, hr, show wordPower μ n (fun w => -coherentMismatch H U w) =
    wordPower μ n (coherentMismatch H U) by simp [wordPower]] at he

/-- Both attenuated relay words obey the physical cap and the coherent
matching estimate. The information estimate is supplied in nats per use. -/
theorem attenuated_cell (hn : 0 < n) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hH : Measurable H) (hU : Measurable U)
    (iH : Integrable (fun w => ‖H w‖ ^ 2) μ)
    (iU : Integrable (fun w => ‖U w‖ ^ 2) μ)
    (pH : wordPower μ n H ≤ 1) (pU : wordPower μ n U ≤ 1) {J : ℝ}
    (hf : info μ H U ≠ ⊤) (hJ : (info μ H U).toReal / n ≤ J) :
    let g := coherentOutputGain μ (fun w => a • H w) (fun w => a • U w)
    0 ≤ gateRate a - g ∧ gateRate a - 5 * (gateRate a - g) ≤ J := by
  let X := fun w => a • H w
  let Y := fun w => a • U w
  have hX : Measurable X := hH.const_smul a
  have hY : Measurable Y := hU.const_smul a
  have iX : Integrable (fun w => ‖X w‖ ^ 2) μ := by
    simpa only [X, norm_smul, mul_pow] using iH.const_mul (‖a‖ ^ 2)
  have iY : Integrable (fun w => ‖Y w‖ ^ 2) μ := by
    simpa only [Y, norm_smul, mul_pow] using iU.const_mul (‖a‖ ^ 2)
  have hP : wordPower μ n (coherentSignal X Y) + wordPower μ n (coherentMismatch X Y) ≤ a ^ 2 := by
    have he := wordPower_half_add_sub (n : ℝ) hX.aestronglyMeasurable hY.aestronglyMeasurable iX iY
    change wordPower μ n (coherentSignal X Y) + wordPower μ n (coherentMismatch X Y) = _ at he
    rw [he, wordPower_smul, wordPower_smul]
    nlinarith [mul_le_mul_of_nonneg_left pH (sq_nonneg a), mul_le_mul_of_nonneg_left pU (sq_nonneg a)]
  have hXY : info μ X Y ≤ info μ H U := by
    have hF : Measurable (fun x : Space n => a • x) := measurable_id.const_smul a
    refine (Accounting.KL.info_map_le μ hX hU hF).trans ?_
    rw [info_comm hX hU, info_comm hH hU]
    exact Accounting.KL.info_map_le μ hU hH hF
  have hS : Measurable (coherentSignal X Y) := by unfold coherentSignal; fun_prop
  exact cell_loss ha (wordPower_nonneg (by positivity) _) (wordPower_nonneg (by positivity) _) hP
    (gaussianSmoothedGain_le hn hS (coherentSignal_energy hX hY iX iY))
    (conditional_left_le hn hX hY iX iY) (conditional_right_le hn hX hY iX iY)
    (coherentCellInformationResidual hn hX hY iX iY (ne_top_of_le_ne_top hf hXY))
    ((div_le_div_of_nonneg_right (ENNReal.toReal_mono hf hXY) (by positivity)).trans hJ)

end Cell


section Cut

open RelayChannel
open Accounting.KL (pick)

variable {V ι E : Type} [Fintype V] [Fintype ι] [MeasurableSpace E]
  [StandardBorelSpace E] [Nonempty E] {n : ℕ} (N : RelayChannel V) (c : RelayCode V n)
  {L B : Set V} {Y : c.Base → ι → E}

/-- A noisy-cut estimate for a finite collection of output labels.
The labels may include independent local randomness as long as each
boundary observation can be read from the collection. -/
private theorem family_cut (hc : N.Cut L B) (hY : Measurable Y)
    (read : (ι → E) → V → Space n) (hr : Measurable read)
    (hread : read ∘ Y = N.boundary c B)
    (T : ι → Set V) (ht : ∀ i, Disjoint L (T i))
    (hd : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hdep : ∀ i, ∀ S : Set V, L ⊆ S → T i ⊆ S → ∀ w : c.Base,
      Y (upstream c S w) i = Y w i)
    (hfin : ∀ i, info c.baseLaw (upstream c L) (fun w => Y w i) ≠ ∞) :
    ScalarIC.totalCorrelation (c.baseLaw.map Y) ≠ ∞ ∧
    N.messageInfo c + (ScalarIC.totalCorrelation (c.baseLaw.map Y)).toReal ≤
      ∑ i, (info c.baseLaw (upstream c L) (fun w => Y w i)).toReal := by
  let S : Set ι := Set.univ
  have hi := Accounting.KL.cut_identity c.baseLaw (measurable_upstream c L) hY S
    (fun s hs i _ hi => fresh_family c hY T (fun j _ => ht j) hd
      (fun j _ => hdep j) s hs i (Set.mem_univ _) hi)
  let ν := c.baseLaw.map Y
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have he := Accounting.KL.tc_reindex ν id Function.injective_id
  change ScalarIC.totalCorrelation (ν.map id) = Accounting.KL.tc ν (Set.range id) at he
  rw [Set.range_id, Measure.map_id] at he
  simp only [S, Set.mem_univ, ite_true] at hi
  change _ + Accounting.KL.tc ν Set.univ = _ at hi
  rw [← he] at hi
  have hz : (∑ i, info c.baseLaw (upstream c L) (fun w => Y w i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun i _ => hfin i)
  rw [← hi, ENNReal.add_ne_top] at hz
  let read' := fun x : S → E => read (fun i => x ⟨i, Set.mem_univ _⟩)
  have hr' : Measurable read' := hr.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hp := Accounting.KL.info_map_le c.baseLaw (measurable_upstream c L)
    ((Accounting.KL.measurable_pick S).comp hY) hr'
  have hcomp : read' ∘ (pick S ∘ Y) = N.boundary c B := hread
  rw [hcomp] at hp
  have hm := ENNReal.toReal_mono hz.1 ((N.info_le_cutInfo c hc).trans hp)
  rw [← N.messageInfo_eq] at hm
  have hsum := congrArg ENNReal.toReal hi
  rw [ENNReal.toReal_add hz.1 hz.2, ENNReal.toReal_sum (fun i _ => hfin i)] at hsum
  refine ⟨hz.2, ?_⟩
  linarith


/-- Information through a scalar boundary receiver with fresh noise. -/
private theorem info_at (hc : N.Cut L B) {v : V} (hv : v ∈ B)
    {X : c.Base → Space n} (hX : Measurable X)
    (he : ∀ w, N.observed c v w = X w + w.2 v)
    (hXdep : X ∘ upstream c L = X)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    info c.baseLaw (upstream c L) (N.observed c v) ≠ ∞ ∧
      (info c.baseLaw (upstream c L) (N.observed c v)).toReal = entropy c.baseLaw X - noise n := by
  let Z := fun w : c.Base => w.2 v
  have hZ : Measurable Z := (measurable_pi_apply v).comp measurable_snd
  have hz : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ v).comp measurePreserving_snd).map_eq
  have hd : Disjoint L {v} := Set.disjoint_left.mpr fun x hx hxv =>
    Set.disjoint_left.mp hc.disjoint hx ((Set.mem_singleton_iff.mp hxv).symm ▸ hv)
  have hind : IndepFun (upstream c L) Z c.baseLaw := by
    simpa [Z, mask, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply v)
  have hind' : IndepFun (fun w => (upstream c L w, X w)) Z c.baseLaw := by
    have ht := hind.comp (measurable_id.prodMk hX) measurable_id
    change IndepFun (fun w => (upstream c L w, (X ∘ upstream c L) w)) Z c.baseLaw at ht
    rwa [hXdep] at ht
  rw [funext he]
  exact Parity.info_gaussian (measurable_upstream c L) hX hZ hX hz hXdep.symm hind' hi

private theorem info_pad {f : c.Base → c.Base} (hf : Measurable f)
    {X Z : c.Base → Space n} (hX : Measurable X) (hZ : Measurable Z)
    (hi : IndepFun (fun w => (f w, X w)) Z c.baseLaw) :
    info c.baseLaw f (fun w => (X w, Z w)) = info c.baseLaw f X := by
  refine le_antisymm (info_noise hf hX hZ hi measurable_id) ?_
  exact Accounting.KL.info_map_le c.baseLaw hf (hX.prodMk hZ) measurable_fst

end Cut

section Network

open RelayChannel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  (C : ScalarIC ι) (h : ι → ℚ) (c : RelayCode (Node ι) n)
local notation "N" => channel C h
local notation "tx" => RelayChannel.transmit (channel C h) c

private def gateUp : Set (Node ι) := Set.range Node.R
private def gateB : Set (Node ι) := Set.range Node.P
private def destB : Set (Node ι) := Set.range Node.D
private def destUp : Set (Node ι) := destBᶜ

private theorem gate_cut : (N).Cut gateUp gateB where
  disjoint := by simp [gateUp, gateB, Set.disjoint_left]
  source := by intro i; cases i <;> simp [channel, sourceGain, gateUp]
  sink := by intro i; cases i <;> simp [channel, sinkGain, gateUp]
  parents := by
    intro i j
    cases i <;> cases j <;> simp [gateUp, gateB, channel, gain]
  children := by
    intro i j
    cases i <;> cases j <;> simp [gateUp, gateB, channel, gain]

private theorem dest_cut : (N).Cut destUp destB where
  disjoint := disjoint_compl_left
  source := by intro i; cases i <;> simp [channel, sourceGain, destUp, destB]
  sink := by intro i; cases i <;> simp [channel, sinkGain, destUp, destB]
  parents := by
    intro i j
    cases j <;> cases i <;> simp [destUp, destB, channel, gain]
  children := by
    intro i j
    cases i <;> cases j <;> simp [destUp, destB]

/-- Each label consists of one noisy gate reading and the independent
receiver noise needed to reconstruct the corresponding core word. -/
def labels (w : c.Base) (i : ι) : Space n × Space n :=
  ((N).observed c (.P i) w, w.2 (.E i))

theorem measurable_labels : Measurable (labels C h c) := by
  apply Measurable.of_eval
  intro i
  exact ((N).measurable_observed c _).prodMk ((measurable_pi_apply _).comp measurable_snd)

private theorem tx_fixed {L B : Set (Node ι)} (hc : (N).Cut L B)
    {v : Node ι} (hv : v ∈ L) : tx v ∘ upstream c L = tx v := by
  funext w
  exact (N).transmit_congr c L (fun x y hx hy => hc.parents x y (Or.inl hx) hy)
    (upstream c L w) w rfl (fun x hx => by simp [upstream, mask, hx]) v hv

private theorem txPower (hn : 0 < n) (hp : (N).average c) (u : Node ι) :
    wordPower c.baseLaw n (tx u) ≤ 1 :=
  (div_le_iff₀ (by positivity)).mpr (by simpa using (hp.2 u).2)

private def gateNoiseNodes (i : ι) : Set (Node ι) := {.P i, .E i}

private theorem gate_fixed (i : ι) {S : Set (Node ι)} (hL : gateUp ⊆ S)
    (hS : gateNoiseNodes i ⊆ S) (w : c.Base) :
    labels C h c (upstream c S w) i = labels C h c w i := by
  exact Prod.ext ((N).observed_on_upstream c (gate_cut C h) (.P i) ⟨i, rfl⟩ hL
    (hS (by simp [gateNoiseNodes])) w)
    (by simp [labels, upstream, mask, hS (show Node.E i ∈ gateNoiseNodes i by simp [gateNoiseNodes])])

private theorem gate_marginal (hn : 0 < n) (hp : (N).average c) (i : ι) :
    let I := info c.baseLaw (upstream c gateUp) (fun w => labels C h c w i)
    I ≠ ∞ ∧ I.toReal / n ≤ gateRate (h i : ℝ) := by
  let X := fun w => (h i : ℝ) • tx (.R i) w
  have hx : Measurable X := ((N).measurable_transmit c (.R i)).const_smul (h i : ℝ)
  have hXdep : X ∘ upstream c gateUp = X := by
    funext w
    simp only [Function.comp_apply, X]
    rw [show tx (.R i) (upstream c gateUp w) = tx (.R i) w from
      congrFun (tx_fixed C h c (gate_cut C h) ⟨i, rfl⟩) w]
  have iX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw := by
    simpa only [X, norm_smul, mul_pow] using (hp.2 (.R i)).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have ho := info_at (N) c (gate_cut C h) (show Node.P i ∈ gateB from ⟨i, rfl⟩)
    hx (fun w => observed_P C h c w i) hXdep iX
  let S : Set (Node ι) := gateUp ∪ {Node.P i}
  have hd : Disjoint S {Node.E i} := by simp [S, gateUp, Set.disjoint_left]
  have hfix : upstream c gateUp ∘ upstream c S = upstream c gateUp := by
    funext w
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j ∈ gateUp <;> simp [upstream, mask, hj, S]
  have hz := (upstream_indep c hd).comp ((measurable_upstream c gateUp).prodMk
    ((N).measurable_observed c (.P i))) (measurable_pi_apply (Node.E i))
  have hobs := (N).observed_on_upstream c (gate_cut C h) (.P i) ⟨i, rfl⟩
    (show gateUp ⊆ S from Set.subset_union_left) (by simp [S])
  simp only [Function.comp_def, hobs, show ∀ w, upstream c gateUp (upstream c S w) =
    upstream c gateUp w from congrFun hfix, mask, Set.mem_singleton_iff, ite_true] at hz
  have hpad := info_pad c (measurable_upstream c gateUp)
    ((N).measurable_observed c (.P i)) ((measurable_pi_apply (Node.E i)).comp measurable_snd) hz
  change info c.baseLaw _ (fun w => ((N).observed c (.P i) w, w.2 (.E i))) ≠ ∞ ∧
    (info c.baseLaw _ (fun w => ((N).observed c (.P i) w, w.2 (.E i)))).toReal / n ≤ _
  simp only [Function.comp_def] at hpad
  rw [hpad]
  refine ⟨ho.1, ?_⟩
  rw [ho.2]
  refine (gaussianSmoothedGain_le hn hx iX).trans ?_
  unfold gateRate X
  rw [wordPower_smul]
  have hnon := wordPower_nonneg (μ := c.baseLaw) (n := n) (by positivity) (tx (.R i))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (txPower C h c hn hp (.R i))
    (sq_nonneg _)).trans_eq (mul_one _)) 1

/-- Entrance cut through the P observations, each counted once. -/
theorem entrance_cut (hn : 0 < n) (hp : (N).average c) :
    ScalarIC.totalCorrelation (c.baseLaw.map (labels C h c)) ≠ ∞ ∧
    (N).messageInfo c / n ≤ (∑ i, gateRate (h i : ℝ)) -
      (ScalarIC.totalCorrelation (c.baseLaw.map (labels C h c))).toReal / n := by
  let read (y : ι → Space n × Space n) (v : Node ι) : Space n :=
    match v with | .P i => (y i).1 | _ => 0
  have hr : Measurable read := by
    apply Measurable.of_eval
    intro v
    cases v <;> first | exact (measurable_pi_apply _).fst | exact measurable_const
  have he : read ∘ labels C h c = (N).boundary c gateB := by
    funext w v
    cases v <;> simp [read, boundary, mask, gateB, labels]
  have hcut := family_cut (N) c (gate_cut C h) (measurable_labels C h c) read hr he
    gateNoiseNodes (fun i => by simp [gateUp, gateNoiseNodes, Set.disjoint_left])
    (fun i j hij => by simp [gateNoiseNodes, Set.disjoint_left, hij])
    (fun i _ => gate_fixed C h c i) (fun i => (gate_marginal C h c hn hp i).1)
  refine ⟨hcut.1, ?_⟩
  apply le_sub_iff_add_le.mpr
  rw [← add_div]
  refine (div_le_div_of_nonneg_right hcut.2 (by positivity)).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ => (gate_marginal C h c hn hp i).2)


/-- The measured output entropy above noise at each coherent receiver,
in nats per channel use. -/
def outputGain (i : ι) : ℝ :=
  coherentOutputGain c.baseLaw (fun w => (h i : ℝ) • tx (.H i) w)
    (fun w => (h i : ℝ) • tx (.U i) w)

private theorem dest_marginal (hp : (N).average c) (i : ι) :
    let I := info c.baseLaw (upstream c destUp) ((N).observed c (.D i))
    I ≠ ∞ ∧ I.toReal / n = outputGain C h c i := by
  let H := fun w => (h i : ℝ) • tx (.H i) w
  let U := fun w => (h i : ℝ) • tx (.U i) w
  let X := coherentSignal H U
  have hH : Measurable H := ((N).measurable_transmit c (.H i)).const_smul (h i : ℝ)
  have hU : Measurable U := ((N).measurable_transmit c (.U i)).const_smul (h i : ℝ)
  have hX : Measurable X := by unfold X coherentSignal; fun_prop
  have iH : Integrable (fun w => ‖H w‖ ^ 2) c.baseLaw := by
    simpa only [H, norm_smul, mul_pow] using (hp.2 (.H i)).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have iU : Integrable (fun w => ‖U w‖ ^ 2) c.baseLaw := by
    simpa only [U, norm_smul, mul_pow] using (hp.2 (.U i)).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have hXdep : X ∘ upstream c destUp = X := by
    have hh := tx_fixed C h c (dest_cut C h) (show Node.H i ∈ destUp by simp [destUp, destB])
    have hu := tx_fixed C h c (dest_cut C h) (show Node.U i ∈ destUp by simp [destUp, destB])
    funext w
    simp only [Function.comp_apply, X, H, U, coherentSignal]
    rw [show tx (.H i) (upstream c destUp w) = tx (.H i) w from congrFun hh w,
      show tx (.U i) (upstream c destUp w) = tx (.U i) w from congrFun hu w]
  have he (w : c.Base) : (N).observed c (.D i) w = X w + w.2 (.D i) := by
    rw [observed_D, Rat.cast_div, Rat.cast_ofNat]
    unfold X coherentSignal H U
    module
  obtain ⟨hf, hm⟩ := info_at (N) c (dest_cut C h) (show Node.D i ∈ destB from ⟨i, rfl⟩)
    hX he hXdep (coherentSignal_energy hH hU iH iU)
  exact ⟨hf, congrArg (· / (n : ℝ)) hm⟩

/-- Destination cut using the fresh observation at each coherent receiver. -/
theorem destination_cut (hn : 0 < n) (hp : (N).average c) :
    (N).messageInfo c / n ≤ ∑ i, outputGain C h c i := by
  let Y (w : c.Base) (i : ι) := (N).observed c (.D i) w
  let read (y : ι → Space n) (v : Node ι) : Space n :=
    match v with | .D i => y i | _ => 0
  have hr : Measurable read := by
    apply Measurable.of_eval
    intro v
    cases v <;> first | exact measurable_pi_apply _ | exact measurable_const
  have he : read ∘ Y = (N).boundary c destB := by
    funext w v
    cases v <;> simp [read, Y, boundary, mask, destB]
  have hc := family_cut (N) c (dest_cut C h)
    (Measurable.of_eval fun i => (N).measurable_observed c (.D i)) read hr he
    (fun i => {Node.D i}) (fun i => Set.disjoint_left.mpr fun x hx hxi =>
      hx ⟨i, (Set.mem_singleton_iff.mp hxi).symm⟩)
    (fun i j hij => by simp [hij])
    (fun i S hL hSi => (N).observed_on_upstream c (dest_cut C h) (.D i) ⟨i, rfl⟩ hL
      (hSi (by simp))) (fun i => (dest_marginal C h c hp i).1)
  refine (div_le_div_of_nonneg_right ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hc.2)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (dest_marginal C h c hp i).2

/-- The word encoder at E reconstructs the physical core input from its label. -/
def encoder (i : ι) (x : Space n × Space n) : Space n :=
  c.relay (.E i) ((h i : ℝ) • c.relay (.P i) x.1 + x.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_encoder (i : ι) : Measurable (encoder h c i) := by
  exact (c.measurable_relay _).comp
    ((((c.measurable_relay (.P i)).comp measurable_fst).const_smul (h i : ℝ)).add measurable_snd)

private theorem encode_eq (i : ι) (w : c.Base) : encoder h c i (labels C h c w i) = tx (.E i) w := by
  rw [transmit_eq, observed_E]
  change _ = c.relay (.E i) ((h i : ℝ) • tx (.P i) w + w.2 (.E i))
  rw [transmit_eq]
  rfl

private theorem core_noise_fresh (i : ι) :
    IndepFun (labels C h c) (fun w : c.Base => w.2 (.U i)) c.baseLaw := by
  let S : Set (Node ι) := {Node.U i}ᶜ
  have hd : Disjoint S {Node.U i} := disjoint_compl_left
  have hg : gateUp ⊆ S := by simp [gateUp, S, Set.subset_def]
  have ht (j : ι) : gateNoiseNodes j ⊆ S := by simp [gateNoiseNodes, S, Set.subset_def]
  have he (w : c.Base) : labels C h c (upstream c S w) = labels C h c w :=
    funext (fun j => gate_fixed C h c j hg (ht j) w)
  simpa only [Function.comp_def, id_eq, he, mask, Set.mem_singleton_iff, ite_true] using
    (upstream_indep c hd).comp (measurable_labels C h c) (measurable_pi_apply (Node.U i))

private theorem core_input_power (hUnit : ∀ i, C.power i = 1) (hp : (N).average c) :
    C.average (c.baseLaw.map (labels C h c)) (encoder h c) := by
  intro i
  have he : Measurable (fun x : ι → Space n × Space n => ‖encoder h c i (x i)‖ ^ 2) :=
    ((measurable_encoder h c i).comp (measurable_pi_apply i)).norm.pow_const _
  have hl := measurable_labels C h c
  constructor
  · apply (integrable_map_measure he.aestronglyMeasurable hl.aemeasurable).mpr
    simpa only [Function.comp_def, encode_eq] using (hp.2 (.E i)).1
  · rw [integral_map hl.aemeasurable he.aestronglyMeasurable, hUnit i, Rat.cast_one, mul_one]
    simpa only [encode_eq] using (hp.2 (.E i)).2

private theorem core_output (i : ι) :
    C.labelOutput (c.baseLaw.map (labels C h c)) (encoder h c) i =
      c.baseLaw.map (fun w => (labels C h c w i, (N).observed c (.U i) w)) := by
  let Z := fun w : c.Base => w.2 (.U i)
  have hz : Measurable Z := (measurable_pi_apply (Node.U i)).comp measurable_snd
  have hz' : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (Node.U i)).comp measurePreserving_snd).map_eq
  have hl := measurable_labels C h c
  let output := fun x : (ι → Space n × Space n) × Space n =>
    (x.1 i, C.signal (fun t => encoder h c t (x.1 t)) i + x.2)
  have hm : Measurable output := by
    refine ((measurable_pi_apply i).comp measurable_fst).prodMk ?_
    exact (Finset.measurable_fun_sum _ fun t _ =>
      ((measurable_encoder h c t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (C.gain i t : ℝ)).add measurable_snd
  change ((c.baseLaw.map (labels C h c)).prod (stdGaussian (Space n))).map output = _
  rw [← hz', ← (core_noise_fresh C h c i).map_prod_eq_prod_map_map hl.aemeasurable hz.aemeasurable,
    Measure.map_map hm (hl.prodMk hz)]
  simp only [output, Function.comp_def, encode_eq, observed_U, Z]

private theorem core_info (i : ι) :
    C.info (c.baseLaw.map (labels C h c)) (encoder h c) i =
      info c.baseLaw (fun w => labels C h c w i) ((N).observed c (.U i)) := by
  have hl : Measurable (fun w => labels C h c w i) :=
    (measurable_pi_apply i).comp (measurable_labels C h c)
  have hv := (N).measurable_observed c (.U i)
  simp only [ScalarIC.info, core_output, Measure.fst_map_prodMk hl hv,
    Measure.snd_map_prodMk hl hv, info]

private theorem helper_noise_fresh (i : ι) :
    IndepFun (fun w => ((N).observed c (.U i) w, labels C h c w i))
      (fun w : c.Base => w.2 (.H i)) c.baseLaw := by
  let S : Set (Node ι) := {Node.H i}ᶜ
  have hd : Disjoint S {Node.H i} := disjoint_compl_left
  have hg : gateUp ⊆ S := by simp [gateUp, S, Set.subset_def]
  have ht (j : ι) : gateNoiseNodes j ⊆ S := by simp [gateNoiseNodes, S, Set.subset_def]
  have he (w : c.Base) (j : ι) : labels C h c (upstream c S w) j = labels C h c w j :=
    gate_fixed C h c j hg (ht j) w
  have hobs (w : c.Base) : (N).observed c (.U i) (upstream c S w) = (N).observed c (.U i) w := by
    simp only [observed_U, ← encode_eq, he]
    simp [upstream, mask, S]
  simpa only [Function.comp_def, id_eq, he, hobs, mask, Set.mem_singleton_iff, ite_true] using
    (upstream_indep c hd).comp (((N).measurable_observed c (.U i)).prodMk
      ((measurable_pi_apply i).comp (measurable_labels C h c))) (measurable_pi_apply (Node.H i))

/-- Relay data processing through the independent helper noise and the
intended core output. -/
theorem relay_info_le (i : ι) :
    info c.baseLaw (tx (.H i)) (tx (.U i)) ≤
      C.info (c.baseLaw.map (labels C h c)) (encoder h c) i := by
  let V := (N).observed c (.U i)
  let A := fun w => labels C h c w i
  have hV : Measurable V := (N).measurable_observed c _
  have hA : Measurable A := (measurable_pi_apply i).comp (measurable_labels C h c)
  have hH := (N).measurable_transmit c (.H i)
  have hM : Measurable (fun p : (Space n × Space n) × Space n =>
      c.relay (.H i) ((h i : ℝ) • c.relay (.P i) p.1.1 + p.2)) :=
    (c.measurable_relay _).comp
      ((((c.measurable_relay (.P i)).comp measurable_fst.fst).const_smul (h i : ℝ)).add measurable_snd)
  rw [core_info]
  change _ ≤ info c.baseLaw A V
  refine (show info c.baseLaw (tx (.H i)) (tx (.U i)) ≤ info c.baseLaw (tx (.H i)) V by
    rw [show tx (.U i) = c.relay (.U i) ∘ V from funext ((N).transmit_eq c (.U i))]
    exact Accounting.KL.info_map_le c.baseLaw hH hV (c.measurable_relay _)).trans ?_
  rw [info_comm hH hV, info_comm hA hV]
  have he : tx (.H i) = fun w => c.relay (.H i) ((h i : ℝ) • c.relay (.P i) (A w).1 + w.2 (.H i)) := by
    funext w
    rw [transmit_eq, observed_H]
    change c.relay (.H i) ((h i : ℝ) • tx (.P i) w + w.2 (.H i)) = _
    rw [transmit_eq]
    rfl
  rw [he]
  exact info_noise hV hA ((measurable_pi_apply _).comp measurable_snd)
    (helper_noise_fresh C h c i) hM

/-- The converse uses the core price only for homogeneous labels of finite
KL total correlation. -/
def FiniteLabelPrice (C : ScalarIC ι) (D K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {l : ℕ}, 0 < l → ∀ {L : Type} [MeasurableSpace L]
    [StandardBorelSpace L] [Nonempty L] (ν : Measure (ι → L)) [IsProbabilityMeasure ν]
    (X : ι → L → Space l), (∀ i, Measurable (X i)) → C.average ν X →
    ScalarIC.totalCorrelation ν ≠ ∞ →
    (∑ i, (C.info ν X i).toReal) ≤ l * D + K * (ScalarIC.totalCorrelation ν).toReal

omit [DecidableEq ι] in
/-- The finite-label price follows from an unrestricted dependence price. -/
theorem finiteLabelPrice_of_dependencePrice {D K : ℝ} (hprice : C.DependencePrice D K) :
    FiniteLabelPrice C D K := by
  refine ⟨hprice.2.1, ?_⟩
  intro l hl L _ _ _ ν _ X hX hp hf
  exact hprice.real hl ν X hX hp hf

/-- The two physical cuts and the core dependence estimate give a
finite-block converse for every expected-power code. -/
theorem message_bound_of_labelPrice (hn : 0 < n) (hp : (N).average c) (hUnit : ∀ i, C.power i = 1)
    (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1) {Cstar ε θ K : ℝ}
    (hprice : FiniteLabelPrice C (Cstar - ε * Fintype.card ι) K)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).messageInfo c / n ≤ (∑ i, gateRate (h i : ℝ)) -
      (ε - θ) * Fintype.card ι / (K + 5) := by
  let S := ∑ i, gateRate (h i : ℝ)
  let G := fun i => outputGain C h c i
  let I := fun i => C.info (c.baseLaw.map (labels C h c)) (encoder h c) i
  let J := ∑ i, (I i).toReal / n
  let δ := S - ∑ i, G i
  let ν := c.baseLaw.map (labels C h c)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_labels C h c).aemeasurable).mpr inferInstance
  have hP := core_input_power C h c hUnit hp
  obtain ⟨hTC, hgate⟩ := entrance_cut C h c hn hp
  have hdest : (N).messageInfo c / n ≤ S - δ := by
    simpa [δ, G] using destination_cut C h c hn hp
  have hcore := hprice.2 hn ν (encoder h c) (measurable_encoder h c) hP hTC
  have hcell (i : ι) : gateRate (h i : ℝ) - 5 * (gateRate (h i : ℝ) - G i) ≤ (I i).toReal / n := by
    have hfin : I i ≠ ∞ := (C.info_le_score ν (measurable_encoder h c) hP hTC i).1
    have hd := relay_info_le C h c i
    exact (attenuated_cell hn (hh i) ((N).measurable_transmit c _) ((N).measurable_transmit c _)
      (hp.2 _).1 (hp.2 _).1 (txPower C h c hn hp _) (txPower C h c hn hp _)
      (ne_top_of_le_ne_top hfin hd)
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin hd) (by positivity))).2
  have hcells : S - 5 * δ ≤ J := by
    have hsumcell := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcell i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsumcell
    exact hsumcell
  have hcore' : J ≤ Cstar - ε * Fintype.card ι + K * ((ScalarIC.totalCorrelation ν).toReal / n) := by
    unfold J
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (by positivity)).mpr
    change (∑ i, (I i).toReal) ≤ _
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    convert hcore using 1
    field_simp
  exact cut_to_gap hprice.1 hgate hdest hcells hcore' hcal

/-- Operational no-case upper bounds for both relay power conventions. -/
theorem capacity_le_of_labelPrice (hUnit : ∀ i, C.power i = 1) (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    {Cstar ε θ K : ℝ} (hprice : FiniteLabelPrice C (Cstar - ε * Fintype.card ι) K)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).capacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) ∧
    (N).averageCapacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) := by
  have hb : ∀ r ∈ {r | (N).averageAchievable r},
      r ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) :=
    fun _ hr => (N).averageAchievable_le (fun l hl x hp => ((N).fano_per_use x).trans
      (message_bound_of_labelPrice C h x hl hp hUnit hh hprice hcal)) hr
  have h0 := (N).zero_achievable
  exact ⟨csSup_le ⟨_, h0⟩ (fun _ hr => hb _ ((N).averageAchievable_of_achievable hr)),
    csSup_le ⟨_, (N).averageAchievable_of_achievable h0⟩ hb⟩

/-- Operational no-case upper bounds from the unrestricted core price. -/
theorem capacity_le (hUnit : ∀ i, C.power i = 1) (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    {Cstar ε θ K : ℝ} (hprice : C.DependencePrice (Cstar - ε * Fintype.card ι) K)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).capacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) ∧
    (N).averageCapacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) :=
  capacity_le_of_labelPrice C h hUnit hh (finiteLabelPrice_of_dependencePrice C hprice) hcal

/-- The entrance cut bounds the per-use information independently of the
core price, for either hypothesis on the underlying core. -/
theorem message_le_gate_sum (hn : 0 < n) (hp : (N).average c) :
    (N).messageInfo c / n ≤ ∑ i, gateRate (h i : ℝ) :=
  (entrance_cut C h c hn hp).2.trans (sub_le_self _ (by positivity))

/-- Any matching achievability result yields equality under both power
conventions by the entrance cut. -/
theorem capacity_eq_gate_sum_of_achievable
    (hAch : (N).achievable (∑ i, gateRate (h i : ℝ))) :
    (N).capacity = (∑ i, gateRate (h i : ℝ)) ∧
    (N).averageCapacity = (∑ i, gateRate (h i : ℝ)) :=
  (N).capacity_eq_of_bounds hAch fun _ hn c hp => message_le_gate_sum C h c hn hp

/-- The operational gap has a uniform denominator when each sender lies
in at most `D` receiver neighborhoods. -/
theorem capacity_le_of_entropyPrice (hUnit : ∀ i, C.power i = 1)
    (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1) {Cstar ε θ K : ℝ}
    (hprice : C.EntropyPrice (Cstar - ε * Fintype.card ι) K)
    (S : ι → Finset ι) (hi : ∀ i, i ∈ S i) (hz : ∀ i j, j ∉ S i → C.gain i j = 0)
    (D : ℕ) (hcount : ∀ x, (Finset.univ.filter fun r => x ∈ S r).card ≤ D)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).capacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + D + 5) ∧
    (N).averageCapacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + D + 5) := by
  apply capacity_le_of_labelPrice C h hUnit hh _ hcal
  refine ⟨add_nonneg hprice.2.1 (Nat.cast_nonneg _), ?_⟩
  intro l hl L _ _ _ ν _ X hX hp hf
  refine GapLocal.labelPrice C ν X hprice hl S hi hz D ?_ hX hp hf
  intro x
  convert hcount x using 3

end Network

end Networks.Gap

#print axioms Networks.Gap.capacity_le_of_labelPrice
#print axioms Networks.Gap.capacity_le
#print axioms Networks.Gap.capacity_eq_gate_sum_of_achievable
#print axioms Networks.Gap.capacity_le_of_entropyPrice
