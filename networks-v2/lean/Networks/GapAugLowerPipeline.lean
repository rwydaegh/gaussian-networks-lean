import Networks.BlockSpace
import Networks.RelayModel

/-!
A fixed packet schedule with seven flush blocks. Each relay applies a word
map to one earlier block of its own observation. Local error tests may
use the independent noise blocks of more than one relay.
-/

noncomputable section

namespace Networks.Gap.AugLower

open Letters.Channel MeasureTheory ProbabilityTheory
open scoped Classical

variable {V M : Type} {n b : ℕ}

def block (a : Fin b) (t : Fin 8) : Fin (b + 7) := ⟨a.val + t.val, by omega⟩

private def schedule (d : Fin 8) (x : Fin b → Space n) (t : Fin (b + 7)) : Space n :=
  if h : d.val ≤ t.val ∧ t.val < b + d.val then x ⟨t.val - d.val, by omega⟩ else 0

@[simp] private theorem schedule_block (d : Fin 8) (x : Fin b → Space n) (a : Fin b) :
    schedule d x (block a d) = x a := by
  simp [schedule, block, a.isLt]

private theorem schedule_energy (d : Fin 8) (x : Fin b → Space n)
    (hx : ∀ a, ‖x a‖^2 ≤ (n : ℝ)) (t : Fin (b + 7)) :
    ‖schedule d x t‖^2 ≤ (n : ℝ) := by
  unfold schedule
  split
  · exact hx _
  · simp

structure Pipeline (V M : Type) (n : ℕ) where
  delay : V → Fin 8
  readAt : V → Fin 8
  past : ∀ i, readAt i < delay i
  sinkAt : Fin 8
  source : M → Space n
  peak_source : ∀ x, ‖source x‖^2 ≤ (n : ℝ)
  relay : V → Space n → Space n
  peak_relay : ∀ i y, ‖relay i y‖^2 ≤ (n : ℝ)
  measurable_relay : ∀ i, Measurable (relay i)
  decode : Space n → M

namespace Pipeline

variable (P : Pipeline V M n)

private def run (i : V) (x : Fin (b + 7) → Space n) : Fin (b + 7) → Space n :=
  schedule (P.delay i) (fun a => P.relay i (x (block a (P.readAt i))))

private theorem run_past (i : V) (t : Fin (b + 7)) (x y : Fin (b + 7) → Space n)
    (he : ∀ s < t, x s = y s) : P.run i x t = P.run i y t := by
  unfold run schedule
  split
  · apply congrArg (P.relay i)
    apply he
    have := P.past i
    simp only [block, Fin.lt_def] at *
    omega
  · rfl

private theorem measurable_run (i : V) : Measurable (P.run (b := b) i) := by
  apply Measurable.of_eval
  intro t
  unfold run schedule
  split
  · exact (P.measurable_relay i).comp (measurable_pi_apply _)
  · exact measurable_const

variable [Fintype M] [Nonempty M] [MeasurableSpace M] [MeasurableSingletonClass M]

def code (b : ℕ) (hm : Measurable P.decode) : RelayCode V ((b + 7) * n) where
  M := Fin b → M
  send := fun x => packBlock (schedule 0 (fun a => P.source (x a)))
  relay := fun i y => packBlock (P.run i (fun t => splitBlock t y))
  measurable_relay := fun i => measurable_packBlock.comp ((P.measurable_run i).comp
    (Measurable.of_eval fun t => measurable_splitBlock t))
  strict := fun i => packBlock_strict _ (P.run_past i)
  decode := fun y a => P.decode (splitBlock (block a P.sinkAt) y)
  measurable_decode := Measurable.of_eval fun _ => hm.comp (measurable_splitBlock _)

theorem code_peak (b : ℕ) (hm : Measurable P.decode) : (P.code b hm).peak := by
  constructor
  · intro x
    exact packBlock_energy _ (schedule_energy 0 _ (fun a => P.peak_source (x a)))
  · intro i y
    apply packBlock_energy
    apply schedule_energy
    exact fun _ => P.peak_relay i _

theorem code_rate (b : ℕ) (hm : Measurable P.decode) : (P.code b hm).rate =
    (b : ℝ) / ((b : ℝ) + 7) * (Real.log (Fintype.card M : ℝ) / n) := by
  change Real.log (Fintype.card (Fin b → M) : ℝ) / (((b + 7) * n : ℕ) : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  push_cast
  rw [div_mul_div_comm]

variable [Fintype V] (H : RelayChannel V) (hm : Measurable P.decode)

omit [Fintype V] in
theorem send_block (a : Fin b) (x : (P.code b hm).M) :
    splitBlock (block a 0) ((P.code b hm).send x) = P.source (x a) := by
  change splitBlock (block a 0) (packBlock (schedule 0 _)) = _
  rw [splitBlock_packBlock, schedule_block]

theorem transmit_block (a : Fin b) (i : V) (w : (P.code b hm).Base) :
    splitBlock (block a (P.delay i)) (H.transmit (P.code b hm) i w) =
      P.relay i (splitBlock (block a (P.readAt i)) (H.observed (P.code b hm) i w)) := by
  rw [H.transmit_eq]
  change splitBlock _ (packBlock (P.run i (fun t => splitBlock t _))) = _
  rw [splitBlock_packBlock, run, schedule_block]

/-- Every packet test uses one unchanged Gaussian block from each relay
and the sink. Different tests or packets may share noise blocks. -/
abbrev Noise (V : Type) (n : ℕ) := (V → Space n) × Space n

def noiseLaw (V : Type) [Fintype V] (n : ℕ) : Measure (Noise V n) :=
  (Measure.pi (fun _ : V => stdGaussian (Space n))).prod (stdGaussian (Space n))

instance noiseLaw_probability : IsProbabilityMeasure (noiseLaw V n) := by
  unfold noiseLaw
  infer_instance

def test (a : Fin b) (w : (P.code b hm).Sample) : M × Noise V n :=
  (w.1.1 a, (fun i => splitBlock (block a (P.readAt i)) (w.1.2 i)),
    splitBlock (block a P.sinkAt) w.2)

theorem test_law (a : Fin b) : MeasurePreserving (P.test hm a) (P.code b hm).law
    ((Letters.Fano.uniform M).prod (noiseLaw V n)) := by
  have hn (t : Fin (b + 7)) : MeasurePreserving (splitBlock t)
      (stdGaussian (Space ((b + 7) * n))) (stdGaussian (Space n)) :=
    (measurePreserving_eval _ t).comp measurePreserving_splitBlock
  have hz : MeasurePreserving
      (fun z : V → Space ((b + 7) * n) => fun i => splitBlock (block a (P.readAt i)) (z i))
      (Measure.pi (fun _ : V => stdGaussian (Space ((b + 7) * n))))
      (Measure.pi (fun _ : V => stdGaussian (Space n))) :=
    measurePreserving_pi _ _ (fun i => hn (block a (P.readAt i)))
  have ht := ((uniform_eval (M := M) a).prod hz).prod (hn (block a P.sinkAt))
  exact (measurePreserving_prodAssoc (Letters.Fano.uniform M)
    (Measure.pi (fun _ : V => stdGaussian (Space n))) (stdGaussian (Space n))).comp ht

theorem error_le {J : Type} [Fintype J] {η : ℝ}
    (bad : J → Set (M × Noise V n)) (hbad : ∀ j, MeasurableSet (bad j))
    (hsmall : ∀ j, ((Letters.Fano.uniform M).prod (noiseLaw V n)).real (bad j) ≤ η)
    (success : ∀ a (w : (P.code b hm).Sample), (∀ j, P.test hm a w ∉ bad j) →
      P.decode (splitBlock (block a P.sinkAt) (H.received (P.code b hm) w)) = w.1.1 a) :
    H.error (P.code b hm) ≤ (Fintype.card (Fin b × J) : ℝ) * η := by
  let e (q : Fin b × J) := P.test hm q.1 ⁻¹' bad q.2
  have hs : {w | (P.code b hm).decode (H.received (P.code b hm) w) ≠ w.1.1} ⊆ ⋃ q, e q := by
    intro w hw
    by_contra he
    apply hw
    funext a
    exact success a w (fun j hj => he (Set.mem_iUnion.mpr ⟨(a,j), hj⟩))
  refine (measureReal_mono (μ := (P.code b hm).law) hs).trans
    ((measureReal_iUnion_fintype_le e).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro q _
  unfold e
  rw [(P.test_law hm q.1).measureReal_preimage (hbad q.2).nullMeasurableSet]
  exact hsmall q.2

end Pipeline

/-- Distinct coordinates of a finite independent product have the
corresponding product law. -/
theorem select_pi {I J A : Type} [Fintype I] [Fintype J] [MeasurableSpace A]
    (e : I ↪ J) (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun z : J → A => fun i => z (e i))
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  have hm : Measurable (fun z : J → A => fun i => z (e i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (e i))
  refine ⟨hm, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  let u := Finset.univ.map e
  let t (j : J) : Set A :=
    if h : j ∈ Set.range e then s (Classical.choose h) else Set.univ
  have hte (i : I) : t (e i) = s i := by
    unfold t
    rw [dite_eq_left (Set.mem_range_self i)]
    congr 1
    exact e.injective (Classical.choose_spec (Set.mem_range_self i))
  have hu : (fun z : J → A => fun i => z (e i)) ⁻¹' Set.univ.pi s = (↑u : Set J).pi t := by
    ext z
    constructor
    · intro hz j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      rw [hte]
      exact hz i (Set.mem_univ _)
    · intro hz i _
      rw [← hte]
      exact hz (e i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hu, Measure.pi_pi_finset, Finset.prod_map]
  simp only [hte]

end Networks.Gap.AugLower
