import Networks.RelayObs
import Networks.RelayCuts
import Networks.Cell
import Networks.Parity

/-! Marginal information ceilings for the actual scalar relay observations. -/

noncomputable section

namespace Networks.Parity

open Letters.Channel Letters.ScoreTest Letters.Smoothed Letters.OutputDivergence
  MeasureTheory ProbabilityTheory InformationTheory RelayChannel Accounting
open scoped ENNReal Classical

/-- The information at a Gaussian observation with an independently
sampled noise word and a signal determined by the upstream label. -/
theorem info_gaussian {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {L : Ω → A} {X Z : Ω → Space n} {f : A → Space n}
    (hL : Measurable L) (hX : Measurable X) (hZ : Measurable Z) (hf : Measurable f)
    (hz : μ.map Z = stdGaussian (Space n)) (hx : X = f ∘ L)
    (hind : IndepFun (fun w => (L w, X w)) Z μ)
    (iX : Integrable (fun w => ‖X w‖ ^ 2) μ) :
    info μ L (fun w => X w + Z w) ≠ ∞ ∧
      (info μ L (fun w => X w + Z w)).toReal = entropy μ X - noise n := by
  let T := fun z : (A × Space n) × Space n => (z.1.1, z.1.2 + z.2)
  have ht : Measurable T := by unfold T; fun_prop
  have hm := hind.map_prod_eq_prod_map_map (hL.prodMk hX).aemeasurable hZ.aemeasurable
  have hj : μ.map (fun w => (L w, X w + Z w)) =
      (μ.prod (stdGaussian (Space n))).map (fun p => (L p.1, X p.1 + p.2)) := by
    calc
      _ = ((μ.map (fun w => (L w, X w))).prod (μ.map Z)).map T := by
        rw [← hm, Measure.map_map ht ((hL.prodMk hX).prodMk hZ)]
        rfl
      _ = _ := by
        have hp := Measure.map_prod_map μ (stdGaussian (Space n)) (hL.prodMk hX) measurable_id
        rw [Measure.map_id] at hp
        rw [hz, hp, Measure.map_map ht ((hL.prodMk hX).prodMap measurable_id)]
        rfl
  have ho : μ.map (fun w => X w + Z w) =
      (μ.prod (stdGaussian (Space n))).map (fun p => X p.1 + p.2) := by
    have he := congrArg Measure.snd hj
    have hu : Measurable (fun w => X w + Z w) := by fun_prop
    have hv : Measurable (fun p : Ω × Space n => X p.1 + p.2) := by fun_prop
    have hl : Measurable (fun p : Ω × Space n => L p.1) := hL.comp measurable_fst
    rwa [Measure.snd_map_prodMk hL hu, Measure.snd_map_prodMk hl hv] at he
  have hc : entropyGiven μ L X = noise n := by
    have he := entropyGiven_translate (μ := μ) hL (measurable_const (a := (0 : Space n))) hf
    simp only [zero_add] at he
    rw [hx, Function.comp_def, he, Letters.GaussianChannel.entropyGiven_indep hL measurable_const
      (indepFun_const_left _ _)]
    simp [noise, entropy, density]
  unfold info
  rw [hj, ho, ← hc]
  exact labelled_klDiv hL hX iX

private theorem info_padding {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hL : Measurable L) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun (fun w => (L w, Y w)) Z μ) :
    info μ L (fun w => (Y w, Z w)) = info μ L Y := by
  refine le_antisymm ?_ ?_
  · exact info_noise hL hY hZ hind measurable_id
  · exact info_noise hL (hY.prodMk hZ) measurable_const (indepFun_const_right _ ())
      (w := fun z => z.1.1) measurable_fst.fst

variable {m k n : ℕ} (H : ScalarIC (Fin k)) (aux : Gains m (Fin k))
  (c : RelayCode (Node m (Fin k)) n)
local notation "N" => physical H aux
local notation "tx" => RelayChannel.transmit (physical H aux) c

/-- Pre-noise scalar signal at a receiving node. -/
private def inputAt (v : Node m (Fin k)) (w : c.Base) : Space n :=
  (N).observed c v w - w.2 v

private theorem inputAt_factor {S B : Set (Node m (Fin k))}
    (cut : (N).Cut S B) {v : Node m (Fin k)} (hv : v ∈ B) :
    inputAt H aux c v = (N).observed c v ∘ upstream c S := by
  funext w
  have hno : v ∉ S := fun h => Set.disjoint_left.mp cut.disjoint h hv
  have ht (i : Node m (Fin k)) (hi : i ∈ S) :
      (N).transmit c i (upstream c S w) = (N).transmit c i w :=
    (N).transmit_congr c S (fun x y hx hy => cut.parents x y (Or.inl hx) hy)
      (upstream c S w) w rfl (fun x hx => by simp [upstream, mask, hx]) i hi
  simp only [inputAt, Function.comp_apply, RelayChannel.observed, add_sub_cancel_right]
  have hsum : (∑ i, ((N).gain v i : ℝ) • (N).transmit c i (upstream c S w)) =
      ∑ i, ((N).gain v i : ℝ) • (N).transmit c i w := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : (N).gain v i = 0
    · simp [hz]
    rw [ht i (cut.parents v i (Or.inr hv) hz)]
  rw [hsum]
  simp [upstream, mask, hno]

private theorem info_at {S B : Set (Node m (Fin k))}
    (cut : (N).Cut S B) {v : Node m (Fin k)} (hv : v ∈ B)
    (hi : Integrable (fun w => ‖inputAt H aux c v w‖ ^ 2) c.baseLaw) :
    info c.baseLaw (upstream c S) ((N).observed c v) ≠ ∞ ∧
      (info c.baseLaw (upstream c S) ((N).observed c v)).toReal =
        entropy c.baseLaw (inputAt H aux c v) - noise n := by
  let X := inputAt H aux c v
  let Z := fun w : c.Base => w.2 v
  let L := upstream c S
  have hL : Measurable L := measurable_upstream c S
  have hZ : Measurable Z := (measurable_pi_apply v).comp measurable_snd
  have hz : c.baseLaw.map Z = stdGaussian (Space n) :=
    ((measurePreserving_eval _ v).comp measurePreserving_snd).map_eq
  have hx : X = (N).observed c v ∘ L := inputAt_factor H aux c cut hv
  have hX : Measurable X := hx.symm ▸ ((N).measurable_observed c v).comp hL
  have hind : IndepFun L Z c.baseLaw := by
    have hd : Disjoint S {v} := Set.disjoint_left.mpr fun x h hx =>
      Set.disjoint_left.mp cut.disjoint h (by simpa using hx ▸ hv)
    simpa [L, Z, mask, Function.comp_def] using
      (upstream_indep c hd).comp measurable_id (measurable_pi_apply v)
  have hind' : IndepFun (fun w => (L w, X w)) Z c.baseLaw := by
    rw [hx]
    exact hind.comp (measurable_id.prodMk ((N).measurable_observed c v)) measurable_id
  have he : (fun w => X w + Z w) = (N).observed c v := by
    funext w
    simp [X, Z, inputAt]
  rw [← he]
  exact info_gaussian hL hX hZ ((N).measurable_observed c v) hz hx hind' hi

private theorem info_at_extra {S B : Set (Node m (Fin k))}
    (cut : (N).Cut S B) {v e : Node m (Fin k)} (hv : v ∈ B) (he : e ∉ S) (hev : e ≠ v) :
    info c.baseLaw (upstream c S) (fun w => ((N).observed c v w, w.2 e)) =
      info c.baseLaw (upstream c S) ((N).observed c v) := by
  have hd : Disjoint (S ∪ {v}) {e} := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxe
    have hxe' : x = e := hxe
    subst x
    exact hx.elim he (fun h => hev h)
  have h := (upstream_indep c hd).comp
    ((measurable_upstream c S).prodMk ((N).measurable_observed c v)) (measurable_pi_apply e)
  have hh : upstream c S ∘ upstream c (S ∪ {v}) = upstream c S := by
    funext w
    refine Prod.ext rfl ?_
    funext i
    by_cases hi : i ∈ S
    · simp [upstream, mask, hi]
    · simp [upstream, mask, hi]
  have hobs (w : c.Base) : (N).observed c v (upstream c (S ∪ {v}) w) =
      (N).observed c v w := by
    have Hf := inputAt_factor H aux c cut hv
    have eq1 : inputAt H aux c v (upstream c (S ∪ {v}) w) = inputAt H aux c v w := by
      rw [Hf]
      exact congrArg ((N).observed c v) (congrFun hh w)
    have eq2 : (upstream c (S ∪ {v}) w).2 v = w.2 v := by simp [upstream, mask]
    simp only [inputAt, eq2] at eq1
    exact sub_left_inj.mp eq1
  change IndepFun (fun w => ((upstream c S ∘ upstream c (S ∪ {v})) w,
    (N).observed c v (upstream c (S ∪ {v}) w))) _ _ at h
  rw [hh] at h
  simp only [hobs, mask, Set.mem_singleton_iff, ite_true, Function.comp_def] at h
  exact info_padding (measurable_upstream c S) ((N).measurable_observed c v)
    ((measurable_pi_apply e).comp measurable_snd) h

/-- The gate-side and sink-side marginal rates use the corresponding upstream
cut. The Z observation uses the same marginal in both cuts. -/
def marginal (o : Obs m k) : ℝ :=
  (info c.baseLaw (upstream c (if o ∈ gates ∪ Z then gateUpstream else destUpstream))
    (fun w => observations H aux c w o)).toReal / n

private def marginalInfo (S : Set (Node m (Fin k))) (o : Obs m k) :=
  info c.baseLaw (upstream c S) (fun w => observations H aux c w o)

private def receiverRate (S : Set (Node m (Fin k))) (o : Obs m k) (X : c.Base → Space n) : Prop :=
  marginalInfo H aux c S o ≠ ∞ ∧
    (marginalInfo H aux c S o).toReal = entropy c.baseLaw X - noise n

private theorem padded_receiver {S B : Set (Node m (Fin k))} (cut : (N).Cut S B)
    {o : Obs m k} {v : Node m (Fin k)} (hv : v ∈ B)
    (ho : (fun w => observations H aux c w o) = fun w => ((N).observed c v w, (0 : Space n)))
    {X : c.Base → Space n} (hx : inputAt H aux c v = X)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    receiverRate H aux c S o X := by
  have he := info_padding (measurable_upstream c S) ((N).measurable_observed c v)
    (measurable_const (a := (0 : Space n))) (indepFun_const_right (μ := c.baseLaw) _ _)
  unfold receiverRate marginalInfo
  rw [ho, he, ← hx]
  exact info_at H aux c cut hv (hx.symm ▸ hi)

local notation "gate" => gateCut H aux (2 ^ k) (1 / 4)
local notation "dst" => destCut H aux (2 ^ k) (1 / 4)

private theorem rate_A (hp : (N).average c) (a : Fin m) (i : Fin k) :
    receiverRate H aux c gateUpstream (.a a i) (tx (.rootA a i)) := by
  have hv : Node.A a i ∈ gateBoundary := rfl
  have hx : inputAt H aux c (.A a i) = tx (.rootA a i) := by
    funext w
    simp [inputAt, physical, observed_A]
  unfold receiverRate marginalInfo
  rw [show (fun w => observations H aux c w (.a a i)) =
    (fun w => ((N).observed c (.A a i) w, w.2 (.E a i))) by rfl]
  rw [info_at_extra H aux c gate hv (e := .E a i) (by simp [gateUpstream, level])
    (by simp), ← hx]
  exact info_at H aux c gate hv (hx.symm ▸ (hp.2 (.rootA a i)).1)

private theorem rate_B (hp : (N).average c) (a : Fin m) (i : Fin k) :
    receiverRate H aux c gateUpstream (.b a i) (tx (.rootB a i)) := by
  have hv : Node.B a i ∈ gateBoundary := rfl
  have hx : inputAt H aux c (.B a i) = tx (.rootB a i) := by
    funext w
    simp [inputAt, physical, observed_B]
  unfold receiverRate marginalInfo
  rw [show (fun w => observations H aux c w (.b a i)) =
    (fun w => ((N).observed c (.B a i) w, w.2 (.H a i))) by rfl]
  rw [info_at_extra H aux c gate hv (e := .H a i) (by simp [gateUpstream, level])
    (by simp), ← hx]
  exact info_at H aux c gate hv (hx.symm ▸ (hp.2 (.rootB a i)).1)

private theorem rate_L (hp : (N).average c) (a : Fin m) (i : Fin k) :
    receiverRate H aux c destUpstream (.l a i) (tx (.L a i)) := by
  apply padded_receiver H aux c dst (v := .F a i) (by simp [destBoundary, level]) rfl
  · funext w
    simp [inputAt, physical, observed_F]
  · exact (hp.2 (.L a i)).1

private theorem rate_D (hp : (N).average c) (a : Fin m) (i : Fin k) :
    receiverRate H aux c destUpstream (.d a i) (coherentSignal (tx (.H a i)) (tx (.U a i))) := by
  apply padded_receiver H aux c dst (v := .D a i) (by simp [destBoundary, level]) rfl
  · funext w
    simp [inputAt, physical, observed_D, halfSum, coherentSignal]
  · exact coherentSignal_energy ((N).measurable_transmit c _) ((N).measurable_transmit c _)
      (hp.2 _).1 (hp.2 _).1

private theorem scaled_energy {X : c.Base → Space n} (β : ℝ)
    (hi : Integrable (fun w => ‖X w‖ ^ 2) c.baseLaw) :
    Integrable (fun w => ‖β • X w‖ ^ 2) c.baseLaw := by
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hi.const_mul _

private def sumSignal : c.Base → Space n := coherentSignal (tx .rootX) (tx .rootY)
private def diffSignal : c.Base → Space n := coherentMismatch (tx .rootX) (tx .rootY)

private theorem sum_energy (hp : (N).average c) :
    Integrable (fun w => ‖sumSignal H aux c w‖ ^ 2) c.baseLaw :=
  coherentSignal_energy ((N).measurable_transmit c _) ((N).measurable_transmit c _)
    (hp.2 _).1 (hp.2 _).1

private theorem diff_energy (hp : (N).average c) :
    Integrable (fun w => ‖diffSignal H aux c w‖ ^ 2) c.baseLaw :=
  coherentMismatch_energy ((N).measurable_transmit c _) ((N).measurable_transmit c _)
    (hp.2 _).1 (hp.2 _).1

private theorem rate_J (hp : (N).average c) :
    receiverRate H aux c gateUpstream .j (fun w => g k • sumSignal H aux c w) := by
  apply padded_receiver H aux c gate (v := .J) rfl rfl
  · funext w
    simp [inputAt, physical, observed_J, halfSum, sumSignal, coherentSignal, g]
  · exact scaled_energy c _ (sum_energy H aux c hp)

private theorem rate_Z {S B : Set (Node m (Fin k))} (cut : (N).Cut S B) (hv : Node.Z ∈ B)
    (hp : (N).average c) :
    receiverRate H aux c S .z (fun w => h • diffSignal H aux c w) := by
  apply padded_receiver H aux c cut (v := .Z) hv rfl
  · funext w
    simp [inputAt, physical, observed_Z, halfDiff, diffSignal, coherentMismatch, h]
  · exact scaled_energy c _ (diff_energy H aux c hp)

private theorem dest_not_gate {o : Obs m k} (ho : o ∈ dest) : o ∉ gates ∪ Z := by
  simp [dest, gates, Accounting.side, Accounting.row, col, A, B, D, J, L, Z] at ho ⊢
  rcases ho with ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ <;> simp

private theorem marginal_gate {o : Obs m k} (ho : o ∈ gates ∪ Z) :
    (marginalInfo H aux c gateUpstream o).toReal / n = marginal H aux c o := by
  simp [marginal, marginalInfo, ho]

private theorem marginal_dest {o : Obs m k} (ho : o ∈ dest) :
    (marginalInfo H aux c destUpstream o).toReal / n = marginal H aux c o := by
  simp [marginal, marginalInfo, dest_not_gate ho]

private theorem gate_a (a : Fin m) (i : Fin k) : Obs.a a i ∈ gates ∪ Z := by
  simp [gates, Accounting.row, A]
private theorem gate_b (a : Fin m) (i : Fin k) : Obs.b a i ∈ gates ∪ Z := by
  simp [gates, Accounting.side, col, B]
private theorem gate_j : Obs.j (m := m) (k := k) ∈ gates ∪ Z := by
  simp [gates, Accounting.side, J]
private theorem gate_z : Obs.z (m := m) (k := k) ∈ gates ∪ Z := by
  simp [Z]
private theorem dest_l (a : Fin m) (i : Fin k) : Obs.l a i ∈ dest := by
  simp [dest, L]
private theorem dest_d (a : Fin m) (i : Fin k) : Obs.d a i ∈ dest := by
  simp [dest, D]

theorem gate_marginals (_hn : 0 < n) (hp : (N).average c) :
    ∀ o ∈ gates ∪ Z,
      (let I := info c.baseLaw (upstream c gateUpstream) (fun w => observations H aux c w o)
       I ≠ ∞ ∧ I.toReal / n = marginal H aux c o) := by
  intro o ho
  refine ⟨?_, marginal_gate H aux c ho⟩
  cases o with
  | a a i => exact (rate_A H aux c hp a i).1
  | b a i => exact (rate_B H aux c hp a i).1
  | j => exact (rate_J H aux c hp).1
  | z => exact (rate_Z H aux c gate rfl hp).1
  | _ => simp [gates, Accounting.side, Accounting.row, col, A, B, J, Z] at ho

theorem dest_marginals (_hn : 0 < n) (hp : (N).average c) :
    ∀ o ∈ dest ∪ Z,
      (let I := info c.baseLaw (upstream c destUpstream) (fun w => observations H aux c w o)
       I ≠ ∞ ∧ I.toReal / n = marginal H aux c o) := by
  intro o ho
  rcases ho with ho | ho
  · refine ⟨?_, marginal_dest H aux c ho⟩
    cases o with
    | l a i => exact (rate_L H aux c hp a i).1
    | d a i => exact (rate_D H aux c hp a i).1
    | _ => simp [dest, L, D] at ho
  · have ho' : o = .z := ho
    subst o
    have hg := rate_Z H aux c gate rfl hp
    have hd := rate_Z H aux c dst (by simp [destBoundary]) hp
    exact ⟨hd.1, by
      change (marginalInfo H aux c destUpstream .z).toReal / n = _
      rw [hd.2, ← hg.2]
      exact marginal_gate H aux c gate_z⟩

private theorem tx_bound (hn : 0 < n) (hp : (N).average c) (v : Node m (Fin k)) :
    wordPower c.baseLaw n (tx v) ≤ 1 :=
  (div_le_iff₀ (by exact_mod_cast hn)).mpr (by simpa using (hp.2 v).2)

private theorem power_scale {X : c.Base → Space n} (β : ℝ) :
    wordPower c.baseLaw n (fun w => β • X w) = β ^ 2 * wordPower c.baseLaw n X := by
  simp only [wordPower, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, mul_div_assoc]

/-- Every per-use entropy introduced in the parity accounting has the
physical marginal value and satisfies its scalar Gaussian power bound. -/
theorem power_bounds (hn : 0 < n) (hp : (N).average c) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1,
      (∀ a i, marginal H aux c (.a a i) ≤ d) ∧
      (∀ a i, marginal H aux c (.b a i) ≤ d) ∧
      marginal H aux c .j ≤ j k p ∧ marginal H aux c .z ≤ f p ∧
      (∀ a i, marginal H aux c (.l a i) ≤ d) ∧
      (∀ a i, marginal H aux c (.d a i) =
        coherentOutputGain c.baseLaw (tx (.H a i)) (tx (.U a i))) := by
  let p := wordPower c.baseLaw n (sumSignal H aux c)
  let q := wordPower c.baseLaw n (diffSignal H aux c)
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hp0 : 0 ≤ p := wordPower_nonneg hn' _
  have hq0 : 0 ≤ q := wordPower_nonneg hn' _
  have hpq : p + q ≤ 1 := coherentWords_power
    ((N).measurable_transmit c _) ((N).measurable_transmit c _) (hp.2 _).1 (hp.2 _).1
    (tx_bound H aux c hn hp .rootX) (tx_bound H aux c hn hp .rootY)
  have norm_bound (v : Node m (Fin k)) :
      (entropy c.baseLaw (tx v) - noise n) / n ≤ d := by
    have hc := gaussianSmoothedGain_le hn ((N).measurable_transmit c v) (hp.2 v).1
    have hs := wordPower_nonneg (μ := c.baseLaw) (n := n) hn' (tx v)
    exact hc.trans (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith [tx_bound H aux c hn hp v])) (by norm_num))
  refine ⟨p, ⟨hp0, by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i
    rw [← marginal_gate H aux c (gate_a a i), (rate_A H aux c hp a i).2]
    exact norm_bound _
  · intro a i
    rw [← marginal_gate H aux c (gate_b a i), (rate_B H aux c hp a i).2]
    exact norm_bound _
  · rw [← marginal_gate H aux c gate_j, (rate_J H aux c hp).2]
    have hm : Measurable (fun w => g k • sumSignal H aux c w) := by
      unfold sumSignal coherentSignal
      have ht := (N).measurable_transmit c
      fun_prop
    have hc := gaussianSmoothedGain_le hn hm (scaled_energy c _ (sum_energy H aux c hp))
    rwa [power_scale c] at hc
  · rw [← marginal_gate H aux c gate_z, (rate_Z H aux c gate rfl hp).2]
    have hm : Measurable (fun w => h • diffSignal H aux c w) := by
      unfold diffSignal coherentMismatch
      have ht := (N).measurable_transmit c
      fun_prop
    have hc := gaussianSmoothedGain_le hn hm (scaled_energy c _ (diff_energy H aux c hp))
    rw [power_scale c] at hc
    exact hc.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by
      gcongr
      linarith)) (by norm_num))
  · intro a i
    rw [← marginal_dest H aux c (dest_l a i), (rate_L H aux c hp a i).2]
    exact norm_bound _
  · intro a i
    rw [← marginal_dest H aux c (dest_d a i), (rate_D H aux c hp a i).2]
    rfl

end Networks.Parity
