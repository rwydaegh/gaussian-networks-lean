import Networks.GapConverse
import Networks.GapAugModel

/-! Operational converse for the relay network with optional end banks and
parallel paths into one helper. Rates are in nats per channel use. -/

noncomputable section

namespace Networks.Gap

open MeasureTheory ProbabilityTheory InformationTheory
  Letters.Channel Letters.ScoreTest Letters.OutputDivergence Letters.Smoothed
open scoped ENNReal Classical

section Cut

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

private theorem wordPower_smul (b : ℝ) (X : Ω → Space n) :
    wordPower μ n (fun w => b • X w) = b ^ 2 * wordPower μ n X := by
  unfold wordPower
  simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs, sq_abs]
  ring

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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m p n : ℕ}
  (C : ScalarIC ι) (h : ι → ℚ) (focus : ι) (c : RelayCode (AugNode m p ι) n)
local notation "N" => augChannel C h focus m p
local notation "tx" => RelayChannel.transmit (augChannel C h focus m p) c

private def gateUp : Set (AugNode m p ι) :=
  {u | match u with
    | .first _ | .main (.R _) => True
    | _ => False}

private def gateB : Set (AugNode m p ι) := Set.range (fun i => .main (.P i))

private def destUp : Set (AugNode m p ι) :=
  {u | match u with
    | .main (.D _) | .last _ => False
    | _ => True}

private def destB : Set (AugNode m p ι) := Set.range (fun i => .main (.D i))

private theorem gate_cut : (N).Cut gateUp gateB where
  disjoint := Set.disjoint_left.mpr (by rintro _ hv ⟨i, rfl⟩; exact hv)
  source := by
    intro v
    rcases v with a | v | a | a
    · simp [gateUp]
    · cases v <;> simp [augChannel, augSource, gateUp]
    all_goals simp [augChannel, augSource]
  sink := by
    intro v
    rcases v with a | v | a | a
    · simp [augChannel, augSink]
    · cases v <;> simp [augChannel, augSink, gateUp]
    all_goals simp [gateUp]
  parents := by
    intro v u
    cases v <;> cases u
    case main.main v u =>
      cases v <;> cases u <;> simp [gateUp, gateB, augChannel, augGain, gain]
    case main.pad v b =>
      cases v <;> simp [gateUp, gateB, augChannel, augGain]
    case last.main a u =>
      cases u <;> simp [gateUp, gateB, augChannel, augGain]
    case pad.main a u =>
      cases u <;> simp [gateUp, gateB, augChannel, augGain]
    all_goals simp [gateUp, gateB, augChannel, augGain]
  children := by
    intro v u
    cases v <;> cases u
    case main.main v u =>
      cases v <;> cases u <;> simp [gateUp, gateB, augChannel, augGain, gain]
    case main.first v b =>
      cases v <;> simp [gateUp, gateB, augChannel, augGain]
    case main.pad v b =>
      cases v <;> simp [gateUp, gateB, augChannel, augGain]
    case last.main a u =>
      cases u <;> simp [gateUp, gateB, augChannel, augGain]
    case pad.main a u =>
      cases u <;> simp [gateUp, gateB, augChannel, augGain]
    all_goals simp [gateUp, gateB, augChannel, augGain]

private theorem dest_cut : (N).Cut destUp destB where
  disjoint := Set.disjoint_left.mpr (by rintro _ hv ⟨i, rfl⟩; exact hv)
  source := by
    intro v
    rcases v with a | v | a | a
    · simp [destUp]
    · cases v <;> simp [augChannel, augSource, destUp]
    all_goals simp [augChannel, augSource]
  sink := by
    intro v
    rcases v with a | v | a | a
    · simp [augChannel, augSink]
    · cases v <;> simp [augChannel, augSink, destUp]
    all_goals simp [destUp, augChannel, augSink]
  parents := by
    intro v u
    cases v <;> cases u
    case main.main v u =>
      cases v <;> cases u <;> simp [destUp, destB, augChannel, augGain, gain]
    case main.pad v b =>
      cases v <;> simp [destUp, destB, augChannel, augGain]
    case last.main a u =>
      cases u <;> simp [destUp, destB, augChannel, augGain]
    case pad.main a u =>
      cases u <;> simp [destUp, destB, augChannel, augGain]
    all_goals simp [destUp, destB, augChannel, augGain]
  children := by
    intro v u
    cases v <;> cases u
    case main.main v u =>
      cases v <;> cases u <;> simp [destUp, destB, augChannel, augGain, gain]
    case main.first v b =>
      cases v <;> simp [destUp, destB, augChannel, augGain]
    case main.pad v b =>
      cases v <;> simp [destUp, destB, augChannel, augGain]
    case last.main a u =>
      cases u <;> simp [destUp, destB, augChannel, augGain]
    case pad.main a u =>
      cases u <;> simp [destUp, destB, augChannel, augGain]
    all_goals simp [destUp, destB, augChannel, augGain]

/-- Each label consists of one noisy gate reading and the independent
receiver noise needed to reconstruct the corresponding core word. -/
def augLabels (w : c.Base) (i : ι) : Space n × Space n :=
  ((N).observed c (.main (.P i)) w, w.2 (.main (.E i)))

theorem measurable_augLabels : Measurable (augLabels C h focus c) := by
  apply Measurable.of_eval
  intro i
  exact ((N).measurable_observed c _).prodMk ((measurable_pi_apply _).comp measurable_snd)

private theorem tx_fixed {L B : Set (AugNode m p ι)} (hc : (N).Cut L B)
    {v : AugNode m p ι} (hv : v ∈ L) : tx v ∘ upstream c L = tx v := by
  funext w
  exact (N).transmit_congr c L (fun x y hx hy => hc.parents x y (Or.inl hx) hy)
    (upstream c L w) w rfl (fun x hx => by simp [upstream, mask, hx]) v hv

private theorem txPower (hn : 0 < n) (hp : (N).average c) (u : AugNode m p ι) :
    wordPower c.baseLaw n (tx u) ≤ 1 :=
  (div_le_iff₀ (by positivity)).mpr (by simpa using (hp.2 u).2)

private def gateNoiseNodes (i : ι) : Set (AugNode m p ι) := {.main (.P i), .main (.E i)}

private theorem gate_fixed (i : ι) {S : Set (AugNode m p ι)} (hL : gateUp ⊆ S)
    (hS : gateNoiseNodes i ⊆ S) (w : c.Base) :
    augLabels C h focus c (upstream c S w) i = augLabels C h focus c w i := by
  exact Prod.ext ((N).observed_on_upstream c (gate_cut C h focus) (.main (.P i)) ⟨i, rfl⟩ hL
    (hS (by simp [gateNoiseNodes])) w)
    (by simp [augLabels, upstream, mask, hS (show AugNode.main (Node.E i) ∈ gateNoiseNodes i by simp [gateNoiseNodes])])

private theorem gate_marginal (hn : 0 < n) (hp : (N).average c) (i : ι) :
    let I := info c.baseLaw (upstream c gateUp) (fun w => augLabels C h focus c w i)
    I ≠ ∞ ∧ I.toReal / n ≤ gateRate (h i : ℝ) := by
  let X := fun w => (h i : ℝ) • tx (.main (.R i)) w
  have hx : Measurable X := ((N).measurable_transmit c (.main (.R i))).const_smul (h i : ℝ)
  have hXdep : X ∘ upstream c gateUp = X := by
    funext w
    simp only [Function.comp_apply, X]
    rw [show tx (.main (.R i)) (upstream c gateUp w) = tx (.main (.R i)) w from
      congrFun (tx_fixed C h focus c (gate_cut C h focus) (show AugNode.main (Node.R i) ∈ gateUp from trivial)) w]
  have iX : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw := by
    simpa only [X, norm_smul, mul_pow] using (hp.2 (.main (.R i))).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have ho := info_at (N) c (gate_cut C h focus) (show AugNode.main (Node.P i) ∈ gateB from ⟨i, rfl⟩)
    hx (fun w => aug_observed_P C h focus c w i) hXdep iX
  let S : Set (AugNode m p ι) := gateUp ∪ {AugNode.main (Node.P i)}
  have hd : Disjoint S {AugNode.main (Node.E i)} := Set.disjoint_left.mpr (by
    intro v hv hE
    have he := Set.mem_singleton_iff.mp hE
    subst v
    simp [S, gateUp] at hv)
  have hfix : upstream c gateUp ∘ upstream c S = upstream c gateUp := by
    funext w
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j ∈ gateUp <;> simp [upstream, mask, hj, S]
  have hz := (upstream_indep c hd).comp ((measurable_upstream c gateUp).prodMk
    ((N).measurable_observed c (.main (.P i)))) (measurable_pi_apply (AugNode.main (Node.E i)))
  have hobs := (N).observed_on_upstream c (gate_cut C h focus) (.main (.P i)) ⟨i, rfl⟩
    (show gateUp ⊆ S from Set.subset_union_left) (by simp [S])
  simp only [Function.comp_def, hobs, show ∀ w, upstream c gateUp (upstream c S w) =
    upstream c gateUp w from congrFun hfix, mask, Set.mem_singleton_iff, ite_true] at hz
  have hpad := info_pad c (measurable_upstream c gateUp)
    ((N).measurable_observed c (.main (.P i))) ((measurable_pi_apply (AugNode.main (Node.E i))).comp measurable_snd) hz
  change info c.baseLaw _ (fun w => ((N).observed c (.main (.P i)) w, w.2 (.main (.E i)))) ≠ ∞ ∧
    (info c.baseLaw _ (fun w => ((N).observed c (.main (.P i)) w, w.2 (.main (.E i))))).toReal / n ≤ _
  simp only [Function.comp_def] at hpad
  rw [hpad]
  refine ⟨ho.1, ?_⟩
  rw [ho.2]
  refine (gaussianSmoothedGain_le hn hx iX).trans ?_
  unfold gateRate X
  rw [wordPower_smul]
  have hnon := wordPower_nonneg (μ := c.baseLaw) (n := n) (by positivity) (tx (.main (.R i)))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (txPower C h focus c hn hp (.main (.R i)))
    (sq_nonneg _)).trans_eq (mul_one _)) 1

/-- Entrance cut through the P observations, each counted once. -/
theorem augEntrance_cut (hn : 0 < n) (hp : (N).average c) :
    ScalarIC.totalCorrelation (c.baseLaw.map (augLabels C h focus c)) ≠ ∞ ∧
    (N).messageInfo c / n ≤ (∑ i, gateRate (h i : ℝ)) -
      (ScalarIC.totalCorrelation (c.baseLaw.map (augLabels C h focus c))).toReal / n := by
  let read (y : ι → Space n × Space n) (v : AugNode m p ι) : Space n :=
    match v with | .main (.P i) => (y i).1 | _ => 0
  have hr : Measurable read := by
    apply Measurable.of_eval
    intro v
    cases v with
    | main v => cases v <;> first | exact (measurable_pi_apply _).fst | exact measurable_const
    | first _ | last _ | pad _ => exact measurable_const
  have he : read ∘ augLabels C h focus c = (N).boundary c gateB := by
    funext w v
    cases v with
    | main v => cases v <;> simp [read, boundary, mask, gateB, augLabels]
    | first _ | last _ | pad _ => simp [read, boundary, mask, gateB]
  have hcut := family_cut (N) c (gate_cut C h focus) (measurable_augLabels C h focus c) read hr he
    gateNoiseNodes (fun i => Set.disjoint_left.mpr (by
      intro v hv ht
      rcases (show v = .main (.P i) ∨ v = .main (.E i) by simpa [gateNoiseNodes] using ht)
        with rfl | rfl <;> exact hv))
    (fun i j hij => by simp [gateNoiseNodes, Set.disjoint_left, hij])
    (fun i _ => gate_fixed C h focus c i) (fun i => (gate_marginal C h focus c hn hp i).1)
  refine ⟨hcut.1, ?_⟩
  apply le_sub_iff_add_le.mpr
  rw [← add_div]
  refine (div_le_div_of_nonneg_right hcut.2 (by positivity)).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ => (gate_marginal C h focus c hn hp i).2)


/-- The measured output entropy above noise at each coherent receiver,
in nats per channel use. -/
def augOutputGain (i : ι) : ℝ :=
  coherentOutputGain c.baseLaw (fun w => (h i : ℝ) • tx (.main (.H i)) w)
    (fun w => (h i : ℝ) • tx (.main (.U i)) w)

private theorem dest_marginal (hp : (N).average c) (i : ι) :
    let I := info c.baseLaw (upstream c destUp) ((N).observed c (.main (.D i)))
    I ≠ ∞ ∧ I.toReal / n = augOutputGain C h focus c i := by
  let H := fun w => (h i : ℝ) • tx (.main (.H i)) w
  let U := fun w => (h i : ℝ) • tx (.main (.U i)) w
  let X := coherentSignal H U
  have hH : Measurable H := ((N).measurable_transmit c (.main (.H i))).const_smul (h i : ℝ)
  have hU : Measurable U := ((N).measurable_transmit c (.main (.U i))).const_smul (h i : ℝ)
  have hX : Measurable X := by unfold X coherentSignal; fun_prop
  have iH : Integrable (fun w => ‖H w‖ ^ 2) c.baseLaw := by
    simpa only [H, norm_smul, mul_pow] using (hp.2 (.main (.H i))).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have iU : Integrable (fun w => ‖U w‖ ^ 2) c.baseLaw := by
    simpa only [U, norm_smul, mul_pow] using (hp.2 (.main (.U i))).1.const_mul (‖(h i : ℝ)‖ ^ 2)
  have hXdep : X ∘ upstream c destUp = X := by
    have hh := tx_fixed C h focus c (dest_cut C h focus) (show AugNode.main (Node.H i) ∈ destUp by simp [destUp])
    have hu := tx_fixed C h focus c (dest_cut C h focus) (show AugNode.main (Node.U i) ∈ destUp by simp [destUp])
    funext w
    simp only [Function.comp_apply, X, H, U, coherentSignal]
    rw [show tx (.main (.H i)) (upstream c destUp w) = tx (.main (.H i)) w from congrFun hh w,
      show tx (.main (.U i)) (upstream c destUp w) = tx (.main (.U i)) w from congrFun hu w]
  have he (w : c.Base) : (N).observed c (.main (.D i)) w = X w + w.2 (.main (.D i)) := by
    rw [aug_observed_D, Rat.cast_div, Rat.cast_ofNat]
    unfold X coherentSignal H U
    module
  obtain ⟨hf, hm⟩ := info_at (N) c (dest_cut C h focus) (show AugNode.main (Node.D i) ∈ destB from ⟨i, rfl⟩)
    hX he hXdep (coherentSignal_energy hH hU iH iU)
  exact ⟨hf, congrArg (· / (n : ℝ)) hm⟩

/-- Destination cut using the fresh observation at each coherent receiver. -/
theorem augDestination_cut (hn : 0 < n) (hp : (N).average c) :
    (N).messageInfo c / n ≤ ∑ i, augOutputGain C h focus c i := by
  let Y (w : c.Base) (i : ι) := (N).observed c (.main (.D i)) w
  let read (y : ι → Space n) (v : AugNode m p ι) : Space n :=
    match v with | .main (.D i) => y i | _ => 0
  have hr : Measurable read := by
    apply Measurable.of_eval
    intro v
    cases v with
    | main v => cases v <;> first | exact measurable_pi_apply _ | exact measurable_const
    | first _ | last _ | pad _ => exact measurable_const
  have he : read ∘ Y = (N).boundary c destB := by
    funext w v
    cases v with
    | main v => cases v <;> simp [read, Y, boundary, mask, destB]
    | first _ | last _ | pad _ => simp [read, boundary, mask, destB]
  have hc := family_cut (N) c (dest_cut C h focus)
    (Measurable.of_eval fun i => (N).measurable_observed c (.main (.D i))) read hr he
    (fun i => {AugNode.main (Node.D i)}) (fun i => Set.disjoint_left.mpr (by
      intro x hx hxi
      have he := Set.mem_singleton_iff.mp hxi
      subst x
      exact hx))
    (fun i j hij => by simp [hij])
    (fun i S hL hSi => (N).observed_on_upstream c (dest_cut C h focus) (.main (.D i)) ⟨i, rfl⟩ hL
      (hSi (by simp))) (fun i => (dest_marginal C h focus c hp i).1)
  refine (div_le_div_of_nonneg_right ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hc.2)
    (by positivity)).trans_eq ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => (dest_marginal C h focus c hp i).2

/-- The word encoder at E reconstructs the physical core input from its label. -/
def augEncoder (i : ι) (x : Space n × Space n) : Space n :=
  c.relay (.main (.E i)) ((h i : ℝ) • c.relay (.main (.P i)) x.1 + x.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_augEncoder (i : ι) : Measurable (augEncoder h c i) := by
  exact (c.measurable_relay _).comp
    ((((c.measurable_relay (.main (.P i))).comp measurable_fst).const_smul (h i : ℝ)).add measurable_snd)

private theorem encode_eq (i : ι) (w : c.Base) : augEncoder h c i (augLabels C h focus c w i) = tx (.main (.E i)) w := by
  rw [transmit_eq, aug_observed_E]
  change _ = c.relay (.main (.E i)) ((h i : ℝ) • tx (.main (.P i)) w + w.2 (.main (.E i)))
  rw [transmit_eq]
  rfl

private theorem core_noise_fresh (i : ι) :
    IndepFun (augLabels C h focus c) (fun w : c.Base => w.2 (.main (.U i))) c.baseLaw := by
  let S : Set (AugNode m p ι) := {AugNode.main (Node.U i)}ᶜ
  have hd : Disjoint S {AugNode.main (Node.U i)} := disjoint_compl_left
  have hg : gateUp ⊆ S := by
    intro v hv
    change v ∉ {AugNode.main (Node.U i)}
    rw [Set.mem_singleton_iff]
    rintro rfl
    exact hv
  have ht (j : ι) : gateNoiseNodes j ⊆ S := by simp [gateNoiseNodes, S, Set.subset_def]
  have he (w : c.Base) : augLabels C h focus c (upstream c S w) = augLabels C h focus c w :=
    funext (fun j => gate_fixed C h focus c j hg (ht j) w)
  simpa only [Function.comp_def, id_eq, he, mask, Set.mem_singleton_iff, ite_true] using
    (upstream_indep c hd).comp (measurable_augLabels C h focus c) (measurable_pi_apply (AugNode.main (Node.U i)))

private theorem core_input_power (hUnit : ∀ i, C.power i = 1) (hp : (N).average c) :
    C.average (c.baseLaw.map (augLabels C h focus c)) (augEncoder h c) := by
  intro i
  have he : Measurable (fun x : ι → Space n × Space n => ‖augEncoder h c i (x i)‖ ^ 2) :=
    ((measurable_augEncoder h c i).comp (measurable_pi_apply i)).norm.pow_const _
  have hl := measurable_augLabels C h focus c
  constructor
  · apply (integrable_map_measure he.aestronglyMeasurable hl.aemeasurable).mpr
    simpa only [Function.comp_def, encode_eq] using (hp.2 (.main (.E i))).1
  · rw [integral_map hl.aemeasurable he.aestronglyMeasurable, hUnit i, Rat.cast_one, mul_one]
    simpa only [encode_eq] using (hp.2 (.main (.E i))).2

private theorem core_output (i : ι) :
    C.labelOutput (c.baseLaw.map (augLabels C h focus c)) (augEncoder h c) i =
      c.baseLaw.map (fun w => (augLabels C h focus c w i, (N).observed c (.main (.U i)) w)) := by
  let Z := fun w : c.Base => w.2 (.main (.U i))
  have hz : Measurable Z := (measurable_pi_apply (AugNode.main (Node.U i))).comp measurable_snd
  have hz' : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ (AugNode.main (Node.U i))).comp measurePreserving_snd).map_eq
  have hl := measurable_augLabels C h focus c
  let output := fun x : (ι → Space n × Space n) × Space n =>
    (x.1 i, C.signal (fun t => augEncoder h c t (x.1 t)) i + x.2)
  have hm : Measurable output := by
    refine ((measurable_pi_apply i).comp measurable_fst).prodMk ?_
    exact (Finset.measurable_fun_sum _ fun t _ =>
      ((measurable_augEncoder h c t).comp
          ((measurable_pi_apply t).comp measurable_fst)).const_smul (C.gain i t : ℝ)).add measurable_snd
  change ((c.baseLaw.map (augLabels C h focus c)).prod (stdGaussian (Space n))).map output = _
  rw [← hz', ← (core_noise_fresh C h focus c i).map_prod_eq_prod_map_map hl.aemeasurable hz.aemeasurable,
    Measure.map_map hm (hl.prodMk hz)]
  simp only [output, Function.comp_def, encode_eq, aug_observed_U, Z]

private theorem core_info (i : ι) :
    C.info (c.baseLaw.map (augLabels C h focus c)) (augEncoder h c) i =
      info c.baseLaw (fun w => augLabels C h focus c w i) ((N).observed c (.main (.U i))) := by
  have hl : Measurable (fun w => augLabels C h focus c w i) :=
    (measurable_pi_apply i).comp (measurable_augLabels C h focus c)
  have hv := (N).measurable_observed c (.main (.U i))
  simp only [ScalarIC.info, core_output, Measure.fst_map_prodMk hl hv,
    Measure.snd_map_prodMk hl hv, info]


private def helperNoiseNodes (i : ι) : Set (AugNode m p ι) :=
  {u | match u with
    | .main (.H j) => j = i
    | .pad _ => True
    | _ => False}

/-- All noises used to relay a label to its helper are fresh with respect to
the core observation and that label. -/
private theorem helper_noise_fresh (i : ι) :
    IndepFun (fun w => ((N).observed c (.main (.U i)) w, augLabels C h focus c w i))
      (fun w : c.Base => mask (helperNoiseNodes i) w.2) c.baseLaw := by
  let S : Set (AugNode m p ι) := (helperNoiseNodes i)ᶜ
  have hd : Disjoint S (helperNoiseNodes i) := disjoint_compl_left
  have hg : gateUp ⊆ S := by
    intro v hv
    cases v with
    | first a => simp [S, helperNoiseNodes]
    | main v => cases v <;> simp_all [gateUp, S, helperNoiseNodes]
    | last a | pad a => exact hv.elim
  have ht (j : ι) : gateNoiseNodes j ⊆ S := by
    intro v hv
    rcases (show v = .main (.P j) ∨ v = .main (.E j) by
      simpa [gateNoiseNodes] using hv) with rfl | rfl <;> simp [S, helperNoiseNodes]
  have he (w : c.Base) (j : ι) :
      augLabels C h focus c (upstream c S w) j = augLabels C h focus c w j :=
    gate_fixed C h focus c j hg (ht j) w
  have hobs (w : c.Base) :
      (N).observed c (.main (.U i)) (upstream c S w) = (N).observed c (.main (.U i)) w := by
    simp only [aug_observed_U, ← encode_eq, he]
    simp [upstream, mask, S, helperNoiseNodes]
  simpa only [Function.comp_def, id_eq, he, hobs] using
    (upstream_indep c hd).comp (((N).measurable_observed c (.main (.U i))).prodMk
      ((measurable_pi_apply i).comp (measurable_augLabels C h focus c))) measurable_id

/-- Recover the helper transmission from its own label and its local noises.
With padding, the label is sent through the parallel paths to the helper. -/
private def helperWord (i : ι) (x : (Space n × Space n) × (AugNode m p ι → Space n)) :
    Space n :=
  c.relay (.main (.H i))
    ((if p ≠ 0 ∧ i = focus then
        ∑ a, (h i : ℝ) • c.relay (.pad a)
          ((h focus : ℝ) • c.relay (.main (.P focus)) x.1.1 + x.2 (.pad a))
      else (h i : ℝ) • c.relay (.main (.P i)) x.1.1) + x.2 (.main (.H i)))

omit [Fintype ι] in
private theorem measurable_helperWord (i : ι) : Measurable (helperWord h focus c i) := by
  unfold helperWord
  apply (c.measurable_relay _).comp
  apply Measurable.add _ ((measurable_pi_apply _).comp measurable_snd)
  split_ifs
  · apply Finset.measurable_fun_sum
    intro a _
    exact ((c.measurable_relay (.pad a)).comp
      ((((c.measurable_relay (.main (.P focus))).comp measurable_fst.fst).const_smul
        (h focus : ℝ)).add ((measurable_pi_apply (AugNode.pad a)).comp measurable_snd))).const_smul
      (h i : ℝ)
  · exact ((c.measurable_relay (.main (.P i))).comp measurable_fst.fst).const_smul (h i : ℝ)

private theorem helperWord_eq (i : ι) (w : c.Base) :
    helperWord h focus c i (augLabels C h focus c w i, mask (helperNoiseNodes i) w.2) =
      tx (.main (.H i)) w := by
  have hH : mask (helperNoiseNodes i) w.2 (.main (.H i)) = w.2 (.main (.H i)) := by
    simp [mask, helperNoiseNodes]
  have hpad (a : Fin p) : mask (helperNoiseNodes i) w.2 (.pad a) = w.2 (.pad a) := by
    simp [mask, helperNoiseNodes]
  rw [transmit_eq, aug_observed_H]
  simp only [helperWord, hH, hpad]
  by_cases hi : p ≠ 0 ∧ i = focus
  · obtain ⟨hp, rfl⟩ := hi
    simp only [hp, ne_eq, not_false_eq_true, and_self, ite_true]
    apply congrArg (fun z : Space n => c.relay (.main (.H i)) (z + w.2 (.main (.H i))))
    apply Finset.sum_congr rfl
    intro a _
    rw [(augChannel C h i m p).transmit_eq c (.pad a) w, aug_observed_pad]
    simp only [augLabels, (augChannel C h i m p).transmit_eq c (.main (.P i)) w]
  · simp only [ite_eq_right hi]
    rw [(N).transmit_eq c (.main (.P i)) w]
    rfl

/-- Apply data processing through the independent helper noises and the
intended core output. -/
theorem augRelay_info_le (i : ι) :
    info c.baseLaw (tx (.main (.H i))) (tx (.main (.U i))) ≤
      C.info (c.baseLaw.map (augLabels C h focus c)) (augEncoder h c) i := by
  let V := (N).observed c (.main (.U i))
  let A := fun w => augLabels C h focus c w i
  have hV : Measurable V := (N).measurable_observed c _
  have hA : Measurable A := (measurable_pi_apply i).comp (measurable_augLabels C h focus c)
  have hH := (N).measurable_transmit c (.main (.H i))
  rw [core_info]
  change _ ≤ info c.baseLaw A V
  refine (show info c.baseLaw (tx (.main (.H i))) (tx (.main (.U i))) ≤
      info c.baseLaw (tx (.main (.H i))) V by
    rw [show tx (.main (.U i)) = c.relay (.main (.U i)) ∘ V from
      funext ((N).transmit_eq c (.main (.U i)))]
    exact Accounting.KL.info_map_le c.baseLaw hH hV (c.measurable_relay _)).trans ?_
  rw [info_comm hH hV, info_comm hA hV]
  rw [← funext (helperWord_eq C h focus c i)]
  exact info_noise hV hA ((measurable_mask _).comp measurable_snd)
    (helper_noise_fresh C h focus c i) (measurable_helperWord h focus c i)

/-- The two physical cuts and the core dependence estimate give a
finite-block converse for every expected-power code. -/
theorem augMessage_bound_of_labelPrice (hn : 0 < n) (hp : (N).average c) (hUnit : ∀ i, C.power i = 1)
    (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1) {Cstar ε θ K : ℝ}
    (hprice : FiniteLabelPrice C (Cstar - ε * Fintype.card ι) K)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).messageInfo c / n ≤ (∑ i, gateRate (h i : ℝ)) -
      (ε - θ) * Fintype.card ι / (K + 5) := by
  let S := ∑ i, gateRate (h i : ℝ)
  let G := fun i => augOutputGain C h focus c i
  let I := fun i => C.info (c.baseLaw.map (augLabels C h focus c)) (augEncoder h c) i
  let J := ∑ i, (I i).toReal / n
  let δ := S - ∑ i, G i
  let ν := c.baseLaw.map (augLabels C h focus c)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_augLabels C h focus c).aemeasurable).mpr inferInstance
  have hP := core_input_power C h focus c hUnit hp
  obtain ⟨hTC, hgate⟩ := augEntrance_cut C h focus c hn hp
  have hdest : (N).messageInfo c / n ≤ S - δ := by
    simpa [δ, G] using augDestination_cut C h focus c hn hp
  have hcore := hprice.2 hn ν (augEncoder h c) (measurable_augEncoder h c) hP hTC
  have hcell (i : ι) : gateRate (h i : ℝ) - 5 * (gateRate (h i : ℝ) - G i) ≤ (I i).toReal / n := by
    have hfin : I i ≠ ∞ := (C.info_le_score ν (measurable_augEncoder h c) hP hTC i).1
    have hd := augRelay_info_le C h focus c i
    exact (attenuated_cell hn (hh i) ((N).measurable_transmit c _) ((N).measurable_transmit c _)
      (hp.2 _).1 (hp.2 _).1 (txPower C h focus c hn hp _) (txPower C h focus c hn hp _)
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
theorem augCapacity_le_of_labelPrice (hUnit : ∀ i, C.power i = 1) (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    {Cstar ε θ K : ℝ} (hprice : FiniteLabelPrice C (Cstar - ε * Fintype.card ι) K)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).capacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) ∧
    (N).averageCapacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) := by
  have hb : ∀ r ∈ {r | (N).averageAchievable r},
      r ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + 5) :=
    fun _ hr => (N).averageAchievable_le (fun l hl x hp => ((N).fano_per_use x).trans
      (augMessage_bound_of_labelPrice C h focus x hl hp hUnit hh hprice hcal)) hr
  have h0 := (N).zero_achievable
  exact ⟨csSup_le ⟨_, h0⟩ (fun _ hr => hb _ ((N).averageAchievable_of_achievable hr)),
    csSup_le ⟨_, (N).averageAchievable_of_achievable h0⟩ hb⟩

/-- The entrance cut bounds the per-use information independently of the
core price, for either hypothesis on the underlying core. -/
theorem augMessage_le_gate_sum (hn : 0 < n) (hp : (N).average c) :
    (N).messageInfo c / n ≤ ∑ i, gateRate (h i : ℝ) :=
  (augEntrance_cut C h focus c hn hp).2.trans (sub_le_self _ (by positivity))

/-- The gate sum bounds the capacity for both relay power conventions. -/
theorem augCapacity_le_gate_sum :
    (N).capacity ≤ ∑ i, gateRate (h i : ℝ) ∧
    (N).averageCapacity ≤ ∑ i, gateRate (h i : ℝ) := by
  have hb : ∀ r ∈ {r | (N).averageAchievable r}, r ≤ ∑ i, gateRate (h i : ℝ) :=
    fun _ hr => (N).averageAchievable_le (fun _ hl x hp => ((N).fano_per_use x).trans
      (augMessage_le_gate_sum C h focus x hl hp)) hr
  have h0 := (N).zero_achievable
  exact ⟨csSup_le ⟨_, h0⟩ (fun _ hr => hb _ ((N).averageAchievable_of_achievable hr)),
    csSup_le ⟨_, (N).averageAchievable_of_achievable h0⟩ hb⟩

/-- Any matching achievability result yields equality under both power
conventions by the entrance cut. -/
theorem augCapacity_eq_gate_sum_of_achievable
    (hAch : (N).achievable (∑ i, gateRate (h i : ℝ))) :
    (N).capacity = (∑ i, gateRate (h i : ℝ)) ∧
    (N).averageCapacity = (∑ i, gateRate (h i : ℝ)) :=
  (N).capacity_eq_of_bounds hAch fun _ hn c hp => augMessage_le_gate_sum C h focus c hn hp

/-- The operational gap has a uniform denominator when each sender lies
in at most `D` receiver neighborhoods. -/
theorem augCapacity_le_of_entropyPrice (hUnit : ∀ i, C.power i = 1)
    (hh : ∀ i, (h i : ℝ) ∈ Set.Icc (0 : ℝ) 1) {Cstar ε θ K : ℝ}
    (hprice : C.EntropyPrice (Cstar - ε * Fintype.card ι) K)
    (S : ι → Finset ι) (hi : ∀ i, i ∈ S i) (hz : ∀ i j, j ∉ S i → C.gain i j = 0)
    (D : ℕ) (hcount : ∀ x, (Finset.univ.filter fun r => x ∈ S r).card ≤ D)
    (hcal : Cstar - θ * Fintype.card ι ≤ ∑ i, gateRate (h i : ℝ)) :
    (N).capacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + D + 5) ∧
    (N).averageCapacity ≤ (∑ i, gateRate (h i : ℝ)) - (ε - θ) * Fintype.card ι / (K + D + 5) := by
  apply augCapacity_le_of_labelPrice C h focus hUnit hh _ hcal
  refine ⟨add_nonneg hprice.2.1 (Nat.cast_nonneg _), ?_⟩
  intro l hl L _ _ _ ν _ X hX hp hf
  refine GapLocal.labelPrice C ν X hprice hl S hi hz D ?_ hX hp hf
  intro x
  convert hcount x using 3

end Network

end Networks.Gap

#print axioms Networks.Gap.augCapacity_le_of_labelPrice
#print axioms Networks.Gap.augCapacity_le_gate_sum
#print axioms Networks.Gap.augCapacity_eq_gate_sum_of_achievable
#print axioms Networks.Gap.augCapacity_le_of_entropyPrice
