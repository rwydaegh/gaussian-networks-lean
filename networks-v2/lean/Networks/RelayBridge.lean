import Networks.RelayModel

/-!
Information across a set of scalar receivers in a finite relay network.
The comparison retains each boundary observation once, even if a relay
broadcasts a function of that observation to several later receivers.
-/

noncomputable section

namespace Networks.RelayChannel

open Letters.Channel Letters.ScoreTest MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Classical

variable {ι : Type} [Fintype ι] {n : ℕ} (H : RelayChannel ι) (c : RelayCode ι n)

/-- A cut through noisy observations. The boundary B is disjoint from the
upstream relays U. Every path to the sink meets B, and each relay in B
receives only from upstream. -/
structure Cut (U B : Set ι) : Prop where
  disjoint : Disjoint U B
  source : ∀ i, H.source i ≠ 0 → i ∈ U
  sink : ∀ i, H.sink i ≠ 0 → i ∉ U
  parents : ∀ i j, i ∈ U ∪ B → H.gain i j ≠ 0 → j ∈ U
  children : ∀ i j, j ∈ U → H.gain i j ≠ 0 → i ∈ U ∪ B

/-- Keeping the original index type makes projections between different
parts of the network explicit. Coordinates outside the set are constant. -/
def mask (U : Set ι) (x : ι → Space n) : ι → Space n :=
  fun i => if i ∈ U then x i else 0

def upstream (U : Set ι) (w : c.Base) : c.Base := (w.1, mask U w.2)

def boundary (B : Set ι) (w : c.Base) : ι → Space n :=
  mask B (fun i => H.observed c i w)

def cutInfo (U B : Set ι) : ℝ≥0∞ :=
  info c.baseLaw (upstream c U) (H.boundary c B)

omit [Fintype ι] in
theorem measurable_mask (U : Set ι) : Measurable (mask (n := n) U) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ U
  · simp only [mask, ite_eq_left h]
    exact measurable_pi_apply _
  · simp only [mask, ite_eq_right h]
    exact measurable_const

omit [Fintype ι] in
theorem measurable_upstream (U : Set ι) : Measurable (upstream c U) :=
  measurable_fst.prodMk ((measurable_mask U).comp measurable_snd)

theorem measurable_boundary (B : Set ι) : Measurable (H.boundary c B) :=
  (measurable_mask B).comp (Measurable.of_eval (H.measurable_observed c))

private def restore (U : Set ι) (x : U.toFinset → Space n) : ι → Space n :=
  fun i => if h : i ∈ U then x ⟨i, Set.mem_toFinset.mpr h⟩ else 0

private theorem measurable_restore (U : Set ι) : Measurable (restore (n := n) U) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ U
  · simp only [restore, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [restore, dite_eq_right h]
    exact measurable_const

private theorem restore_eq (U : Set ι) (x : ι → Space n) :
    restore U (fun i => x i) = mask U x := by
  funext i
  by_cases h : i ∈ U <;> simp [restore, mask, h]

theorem mask_indep {U V : Set ι} (hd : Disjoint U V) :
    IndepFun (mask U) (mask V) (Measure.pi (fun _ : ι => stdGaussian (Space n))) := by
  have d : Disjoint U.toFinset V.toFinset :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp hd (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  have hi := iIndepFun_pi (μ := fun _ : ι => stdGaussian (Space n))
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (hi.indepFun_finset _ _ d (fun i => measurable_pi_apply i)).comp
    (measurable_restore U) (measurable_restore V)
  simpa only [Function.comp_def, id_eq, restore_eq] using h

/-- An independent outer factor may be added to the first of two
independent statistics without changing their independence. -/
theorem indep_prod_left {A X Y Z : Type} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure A) [IsProbabilityMeasure μ]
    {ν : Measure X} [IsProbabilityMeasure ν] {f : X → Y} {g : X → Z}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g ν) :
    IndepFun (fun w : A × X => (w.1, f w.2)) (fun w => g w.2) (μ.prod ν) := by
  have hp : MeasurePreserving (fun w => (f w, g w)) ν ((ν.map f).prod (ν.map g)) :=
    ⟨hf.prodMk hg, hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable⟩
  have hall := ((measurePreserving_prodAssoc μ (ν.map f) (ν.map g)).symm
    MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id μ).prod hp)
  have hleft := (MeasurePreserving.id μ).prod
    (show MeasurePreserving f ν (ν.map f) from ⟨hf, rfl⟩)
  have hright := (show MeasurePreserving g ν (ν.map g) from ⟨hg, rfl⟩).comp
    (measurePreserving_snd (μ := μ))
  exact (indepFun_iff_map_prod_eq_prod_map_map hleft.measurable.aemeasurable
    hright.measurable.aemeasurable).mpr (by rw [hleft.map_eq, hright.map_eq]; exact hall.map_eq)

/-- Arbitrary disjoint lists of receiver noises remain independent after
adjoining the uniform message to the first list. -/
theorem upstream_indep {U V : Set ι} (hd : Disjoint U V) :
    IndepFun (upstream c U) (fun w : c.Base => mask V w.2) c.baseLaw :=
  indep_prod_left (Letters.Fano.uniform c.M) (measurable_mask U)
    (measurable_mask V) (mask_indep hd)

/-- If a group has no incoming edges from other relays, its trajectory is
determined by the source message and the receiver noises in that group. -/
theorem transmit_congr (U : Set ι)
    (hp : ∀ i j, i ∈ U → H.gain i j ≠ 0 → j ∈ U)
    (x y : c.Base) (hm : x.1 = y.1) (hz : ∀ i ∈ U, x.2 i = y.2 i)
    (i : ι) (hi : i ∈ U) : H.transmit c i x = H.transmit c i y := by
  induction i using WellFounded.induction (measure H.level).wf with
  | h i ih =>
    rw [H.transmit_eq, H.transmit_eq, observed, observed, hm, hz i hi]
    refine congrArg (fun z : Space n => c.relay i ((H.source i : ℝ) • c.send y.1 + z + y.2 i)) ?_
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : H.gain i j = 0
    · simp [h]
    rw [ih j (H.acyclic i j h) (hp i j hi h)]

variable {U B : Set ι}

/-- The output of the cut depends only on the experiment up to and
including the cut. In particular it uses no downstream noise. -/
theorem boundary_upstream (hc : H.Cut U B) (w : c.Base) :
    H.boundary c B (upstream c (U ∪ B) w) = H.boundary c B w := by
  have he (i : ι) (hi : i ∈ U ∪ B) :
      H.transmit c i (upstream c (U ∪ B) w) = H.transmit c i w :=
    H.transmit_congr c (U ∪ B) (fun u v hu h => Or.inl (hc.parents u v hu h))
      (upstream c (U ∪ B) w) w rfl (fun j hj => by simp [upstream, mask, hj]) i hi
  funext i
  by_cases hb : i ∈ B
  · have hi : i ∈ U ∪ B := Or.inr hb
    simp only [boundary, mask, ite_eq_left hb, observed]
    have hn : (upstream c (U ∪ B) w).2 i = w.2 i := by simp [upstream, mask, hi]
    rw [hn]
    refine congrArg (fun z : Space n => (H.source i : ℝ) • c.send w.1 + z + w.2 i) ?_
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : H.gain i j = 0
    · simp [h]
    rw [he j (Or.inl (hc.parents i j hi h))]
  · simp [boundary, mask, hb]

theorem boundary_indep (hc : H.Cut U B) :
    IndepFun (fun w : c.Base => (w.1, H.boundary c B w))
      (fun w => mask (U ∪ B)ᶜ w.2) c.baseLaw := by
  have h := (upstream_indep c (disjoint_compl_right (a := U ∪ B))).comp
    (measurable_fst.prodMk (H.measurable_boundary c B)) measurable_id
  simp only [Function.comp_def, id_eq, H.boundary_upstream c hc] at h
  exact h

/-- To evaluate the downstream maps at prescribed boundary values, fix
one upstream realization. Alter the noise of each boundary receiver so
that its observation equals the prescribed value. -/
private def replay (B : Set ι) (x : c.Base)
    (p : (ι → Space n) × (ι → Space n)) : c.Base :=
  (x.1, fun i => if i ∈ B then x.2 i + (p.1 i - H.observed c i x) else x.2 i + p.2 i)

private theorem measurable_replay (B : Set ι) (x : c.Base) : Measurable (H.replay c B x) := by
  apply measurable_const.prodMk
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ B
  · simp only [ite_eq_left h]
    exact measurable_const.add (((measurable_pi_apply i).comp measurable_fst).sub measurable_const)
  · simp only [ite_eq_right h]
    exact measurable_const.add ((measurable_pi_apply i).comp measurable_snd)

private theorem replay_observed (hc : H.Cut U B) (a : c.M) (w : c.Base)
    (i : ι) (hi : i ∈ B) :
    H.observed c i (H.replay c B (a, 0) (H.boundary c B w, mask (U ∪ B)ᶜ w.2)) =
      H.observed c i w := by
  let y := H.replay c B (a, 0) (H.boundary c B w, mask (U ∪ B)ᶜ w.2)
  have he (j : ι) (hj : j ∈ U) : H.transmit c j y = H.transmit c j (a, 0) := by
    refine H.transmit_congr c U (fun u v hu h => hc.parents u v (Or.inl hu) h)
      y (a, 0) rfl ?_ j hj
    intro l hl
    have hlb := Set.disjoint_left.mp hc.disjoint hl
    simp [y, replay, mask, hlb, hl]
  have hs : (∑ j, (H.gain i j : ℝ) • H.transmit c j y) =
      ∑ j, (H.gain i j : ℝ) • H.transmit c j (a, 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : H.gain i j = 0
    · simp [h]
    rw [he j (hc.parents i j (Or.inr hi) h)]
  have hn : y.2 i = H.observed c i w - H.observed c i (a, 0) := by
    simp [y, replay, boundary, mask, hi]
  change H.observed c i y = _
  rw [observed, hs, hn]
  have hx : y.1 = a := rfl
  rw [hx, show H.observed c i (a, 0) = (H.source i : ℝ) • c.send a +
    (∑ j, (H.gain i j : ℝ) • H.transmit c j (a, 0)) by simp [observed]]
  exact add_sub_cancel _ _

private theorem replay_transmit (hc : H.Cut U B) (a : c.M) (w : c.Base)
    (i : ι) (hi : i ∉ U) :
    H.transmit c i (H.replay c B (a, 0) (H.boundary c B w, mask (U ∪ B)ᶜ w.2)) =
      H.transmit c i w := by
  induction i using WellFounded.induction (measure H.level).wf with
  | h i ih =>
    rw [H.transmit_eq, H.transmit_eq]
    by_cases hb : i ∈ B
    · rw [H.replay_observed c hc a w i hb]
    have hz : H.source i = 0 := by_contra fun h => hi (hc.source i h)
    have hn : (H.replay c B (a, 0) (H.boundary c B w, mask (U ∪ B)ᶜ w.2)).2 i = w.2 i := by
      simp [replay, mask, hi, hb]
    rw [observed, observed, hz, Rat.cast_zero, zero_smul, zero_smul, hn, zero_add, zero_add]
    refine congrArg (fun z : Space n => c.relay i (z + w.2 i)) ?_
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : H.gain i j = 0
    · simp [h]
    have hj : j ∉ U := fun hju => (hc.children i j hju h).elim hi hb
    rw [ih j (H.acyclic i j h) hj]

/-- The signal at the sink is a measurable function of the actual
boundary readings and the independent downstream noises. -/
theorem signal_factor (hc : H.Cut U B) :
    ∃ f : (ι → Space n) × (ι → Space n) → Space n, Measurable f ∧
      ∀ w : c.Base, H.signal c w = f (H.boundary c B w, mask (U ∪ B)ᶜ w.2) := by
  obtain ⟨a⟩ := c.nonempty
  refine ⟨H.signal c ∘ H.replay c B (a, 0),
    (H.measurable_signal c).comp (H.measurable_replay c B (a, 0)), ?_⟩
  intro w
  unfold Function.comp signal
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : H.sink i = 0
  · simp [h]
  rw [H.replay_transmit c hc a w i (hc.sink i h)]

theorem messageInfo_eq :
    H.messageInfo c = (info c.law (fun w => w.1.1) (H.received c)).toReal := by
  simp only [messageInfo, messageOutput, info,
    Measure.fst_map_prodMk measurable_fst.fst (H.measurable_received c),
    Measure.snd_map_prodMk measurable_fst.fst (H.measurable_received c)]

/-- Dropping the sink's final independent noise can only increase the
information available to the decoder. -/
theorem info_received_le :
    info c.law (fun w => w.1.1) (H.received c) ≤ info c.baseLaw Prod.fst (H.signal c) := by
  have hm := H.measurable_signal c
  have hind : IndepFun (fun w : c.Sample => (w.1.1, H.signal c w.1)) Prod.snd c.law :=
    indepFun_prod (measurable_fst.prodMk hm) measurable_id
  have h : info c.law (fun w => w.1.1) (H.received c) ≤
      info c.law (Prod.fst ∘ Prod.fst) (H.signal c ∘ Prod.fst) :=
    info_noise (μ := c.law) (U := Prod.fst ∘ Prod.fst) (V := H.signal c ∘ Prod.fst)
      measurable_fst.fst (hm.comp measurable_fst) measurable_snd hind
      (w := fun p => p.1 + p.2) (measurable_fst.add measurable_snd)
  refine h.trans_eq ?_
  unfold info
  change klDiv (c.law.map ((fun w => (w.1, H.signal c w)) ∘ Prod.fst))
    ((c.law.map (Prod.fst ∘ Prod.fst)).prod (c.law.map (H.signal c ∘ Prod.fst))) = _
  rw [← Measure.map_map (measurable_fst.prodMk hm) measurable_fst,
    ← Measure.map_map measurable_fst measurable_fst, ← Measure.map_map hm measurable_fst,
    RelayCode.law, measurePreserving_fst.map_eq]

/-- Data processing through a noisy cut, in the extended nonnegative reals.
No entropy, finiteness of divergences or power assumption is required. -/
theorem info_le_cutInfo (hc : H.Cut U B) :
    info c.law (fun w => w.1.1) (H.received c) ≤ H.cutInfo c U B := by
  obtain ⟨f, hf, he⟩ := H.signal_factor c hc
  have hb := H.measurable_boundary c B
  have hu := measurable_upstream c U
  refine (H.info_received_le c).trans ?_
  rw [funext he]
  refine (info_noise measurable_fst hb ((measurable_mask _).comp measurable_snd)
    (H.boundary_indep c hc) hf).trans ?_
  rw [cutInfo, info_comm measurable_fst hb, info_comm hu hb]
  exact info_noise hb hu measurable_const
    (indepFun_const_right _ ()) (w := fun p => p.1.1) measurable_fst.fst

theorem messageInfo_le_cutInfo (hc : H.Cut U B) (hf : H.cutInfo c U B ≠ ∞) :
    H.messageInfo c ≤ (H.cutInfo c U B).toReal := by
  rw [H.messageInfo_eq]
  exact ENNReal.toReal_mono hf (H.info_le_cutInfo c hc)

end Networks.RelayChannel
