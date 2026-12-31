import Networks.ExactTopology
import Networks.Payload
import Networks.BlockSpace


/-!
# Seven-block schedule for the positive relay construction

Adapted from the six-block pipeline in Networks.Lower.

One payload occupies offsets 0 through 6. The same relays handle a new
payload in every block. The input to the construction is local coding
data for one payload. Each exceptional set is tested on just one uniform
payload and one standard Gaussian noise block. Interference from other
payloads need not be independent of that test.
-/

noncomputable section

namespace Networks.Exact

open MeasureTheory ProbabilityTheory Letters.Channel
open scoped Classical

variable {ι M : Type} {n b : ℕ}

/-- The block in which payload a is at offset t. -/
def slot (a : Fin b) (t : Fin 7) : Fin (b + 6) := ⟨a.val + t.val, by omega⟩

/-- Transmit zero in every unused block, including startup and flush. -/
def schedule (d : Fin 7) (x : Fin b → Space n) (t : Fin (b + 6)) : Space n :=
  if h : d.val ≤ t.val ∧ t.val < b + d.val then x ⟨t.val - d.val, by omega⟩ else 0

@[simp] theorem schedule_slot (d : Fin 7) (x : Fin b → Space n) (a : Fin b) :
    schedule d x (slot a d) = x a := by
  simp [schedule, slot, a.isLt]

theorem schedule_energy (d : Fin 7) (x : Fin b → Space n) (hx : ∀ a, ‖x a‖^2 ≤ (n : ℝ))
    (t : Fin (b + 6)) : ‖schedule d x t‖^2 ≤ (n : ℝ) := by
  unfold schedule
  split
  · exact hx _
  · simp

/-- A relay can use several earlier observations of its own. In particular
U can store the side broadcasts at offset 2, recover the core observation
at offset 3 and use the parity broadcast at offset 4. -/
structure Pipeline (ι M : Type) [MeasurableSpace M] (n : ℕ) where
  delay : ι → Fin 7
  source : M → Space n
  peak_source : ∀ x, ‖source x‖^2 ≤ (n : ℝ)
  relay : ι → (Fin 7 → Space n) → Space n
  peak_relay : ∀ i y, ‖relay i y‖^2 ≤ (n : ℝ)
  measurable_relay : ∀ i, Measurable (relay i)
  past : ∀ i x y, (∀ t < delay i, x t = y t) → relay i x = relay i y
  decode : Space n → M
  measurable_decode : Measurable decode

namespace Pipeline

variable [MeasurableSpace M] (P : Pipeline ι M n)

def run (i : ι) (x : Fin (b + 6) → Space n) : Fin (b + 6) → Space n :=
  schedule (P.delay i) (fun a => P.relay i (fun t => x (slot a t)))

theorem run_past (i : ι) (t : Fin (b + 6)) (x y : Fin (b + 6) → Space n)
    (he : ∀ s < t, x s = y s) : P.run i x t = P.run i y t := by
  unfold run schedule
  split
  · apply P.past
    intro u hu
    apply he
    simp only [slot, Fin.lt_def] at *
    omega
  · rfl

theorem measurable_run (i : ι) : Measurable (P.run (b := b) i) := by
  apply Measurable.of_eval
  intro t
  unfold run schedule
  split
  · exact (P.measurable_relay i).comp (Measurable.of_eval fun u => measurable_pi_apply _)
  · exact measurable_const

variable [Fintype M] [Nonempty M] [MeasurableSingletonClass M]

/-- An actual code over (b+6)n scalar channel uses. -/
def code (b : ℕ) : RelayCode ι ((b + 6) * n) where
  M := Fin b → M
  send := fun x => packBlock (schedule 0 (fun a => P.source (x a)))
  relay := fun i y => packBlock (P.run i (fun t => splitBlock t y))
  measurable_relay := fun i => measurable_packBlock.comp ((P.measurable_run i).comp
    (Measurable.of_eval fun t => measurable_splitBlock t))
  strict := fun i => packBlock_strict _ (P.run_past i)
  decode := fun y a => P.decode (splitBlock (slot a 6) y)
  measurable_decode := Measurable.of_eval fun _ => P.measurable_decode.comp (measurable_splitBlock _)

theorem code_peak (b : ℕ) : (P.code b).peak := by
  constructor
  · intro x
    exact packBlock_energy _ (schedule_energy 0 _ (fun a => P.peak_source (x a)))
  · intro i y
    apply packBlock_energy
    apply schedule_energy
    exact fun _ => P.peak_relay i _

theorem code_rate (b : ℕ) : (P.code b).rate =
    (b : ℝ) / ((b : ℝ) + 6) * (Real.log (Fintype.card M : ℝ) / n) := by
  change Real.log (Fintype.card (Fin b → M) : ℝ) / (((b + 6) * n : ℕ) : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  push_cast
  rw [div_mul_div_comm]

variable [Fintype ι] (H : RelayChannel ι)

/-- The receiver tests are on a single noise vector, with no conditioning
on the success of any other receiver. None denotes the sink. -/
structure Local (δ : ℝ) where
  ideal : ι → M → Space n
  bad : Option ι → Fin 7 → Set (M × Space n)
  measurable : ∀ i t, MeasurableSet (bad i t)
  small : ∀ i t, ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real (bad i t) ≤ δ
  local_relay : ∀ (i : ι) (x : M) (src : Fin 7 → Space n)
    (tx : Fin 7 → ι → Space n) (z : Fin 7 → Space n),
    src 0 = P.source x → (∀ t, ‖src t‖^2 ≤ (n : ℝ)) →
    (∀ j, H.level j < H.level i → tx (P.delay j) j = ideal j x) →
    (∀ t j, H.level j < H.level i → tx t j = 0 ∨ ∃ y, tx t j = ideal j y) →
    (∀ t j, ‖tx t j‖^2 ≤ (n : ℝ)) → (∀ t, (x, z t) ∉ bad (some i) t) →
    P.relay i (fun t => (H.source i : ℝ) • src t +
      (∑ j, (H.gain i j : ℝ) • tx t j) + z t) = ideal i x
  local_sink : ∀ (x : M) (tx : ι → Space n) (z : Space n),
    (∀ j, P.delay j = 6 → tx j = ideal j x) →
    (x, z) ∉ bad none 6 → P.decode ((∑ j, (H.sink j : ℝ) • tx j) + z) = x

variable {P H} {δ : ℝ} (L : P.Local H δ)

/-- Uniform payload and the noise in one physical block at one terminal. -/
def test (P : Pipeline ι M n) (a : Fin b) (i : Option ι) (t : Fin 7)
    (w : (P.code b).Sample) : M × Space n :=
  (w.1.1 a, splitBlock (slot a t) (match i with | none => w.2 | some j => w.1.2 j))

theorem test_law (P : Pipeline ι M n) (a : Fin b) (i : Option ι) (t : Fin 7) :
    MeasurePreserving (P.test a i t) (P.code b).law
      ((Letters.Fano.uniform M).prod (stdGaussian (Space n))) := by
  have hn : MeasurePreserving (splitBlock (slot a t))
      (stdGaussian (Space ((b + 6) * n))) (stdGaussian (Space n)) :=
    (measurePreserving_eval _ (slot a t)).comp measurePreserving_splitBlock
  have hp : MeasurePreserving (fun x : Fin b → M => x a)
      (Letters.Fano.uniform (Fin b → M)) (Letters.Fano.uniform M) := uniform_eval a
  cases i with
  | none =>
    have hm : MeasurePreserving (fun w : (P.code b).Base => w.1 a)
        (P.code b).baseLaw (Letters.Fano.uniform M) := hp.comp measurePreserving_fst
    exact hm.prod hn
  | some j =>
    have hz : MeasurePreserving (fun w : ι → Space ((b + 6) * n) => splitBlock (slot a t) (w j))
        (Measure.pi (fun _ : ι => stdGaussian (Space ((b + 6) * n)))) (stdGaussian (Space n)) :=
      hn.comp (measurePreserving_eval _ j)
    have hm : MeasurePreserving (fun w : (P.code b).Base => (w.1 a, splitBlock (slot a t) (w.2 j)))
        (P.code b).baseLaw ((Letters.Fano.uniform M).prod (stdGaussian (Space n))) := hp.prod hz
    exact hm.comp measurePreserving_fst

private theorem peak_tx (w : (P.code b).Base) (t : Fin (b+6)) (j : ι) :
    ‖splitBlock t (H.transmit (P.code b) j w)‖^2 ≤ (n : ℝ) := by
  rw [H.transmit_eq]
  change ‖splitBlock t (packBlock (P.run j _))‖^2 ≤ _
  rw [splitBlock_packBlock]
  exact schedule_energy _ _ (fun _ => P.peak_relay j _) _

/-- On the complement of the local exceptional sets, topological induction
recovers every ideal transmitted word for this payload. -/
theorem Local.transmit (w : (P.code b).Sample)
    (hgood : ∀ a i t, P.test a i t w ∉ L.bad i t) (i : ι) (t : Fin (b + 6)) :
    splitBlock t (H.transmit (P.code b) i w.1) =
      schedule (P.delay i) (fun a => L.ideal i (w.1.1 a)) t := by
  induction i using WellFounded.induction (measure (fun i => H.level i)).wf generalizing t with
  | h i ih =>
    rw [H.transmit_eq]
    change splitBlock _ (packBlock (P.run i (fun s => splitBlock s
      (H.observed (P.code b) i w.1)))) = _
    rw [splitBlock_packBlock, run]
    refine congrArg (fun x => schedule (P.delay i) x t) ?_
    funext a
    simp only [RelayChannel.observed, map_add, map_smul, map_sum]
    apply L.local_relay
    · change splitBlock (slot a 0) (packBlock (schedule 0 _)) = _
      rw [splitBlock_packBlock, schedule_slot]
    · intro s
      change ‖splitBlock (slot a s) (packBlock (schedule 0 _))‖^2 ≤ _
      rw [splitBlock_packBlock]
      exact schedule_energy _ _ (fun _ => P.peak_source _) _
    · intro j hj
      rw [ih j hj, schedule_slot]
    · intro s j hj
      rw [ih j hj]
      unfold schedule
      split
      · exact Or.inr ⟨_,rfl⟩
      · exact Or.inl rfl
    · exact fun s j => peak_tx w.1 _ j
    · exact hgood a (some i)

theorem Local.success (w : (P.code b).Sample)
    (hgood : ∀ a i t, P.test a i t w ∉ L.bad i t) :
    (P.code b).decode (H.received (P.code b) w) = w.1.1 := by
  funext a
  change P.decode (splitBlock (slot a 6) (H.received (P.code b) w)) = _
  simp only [RelayChannel.received, RelayChannel.signal, map_add, map_sum, map_smul]
  apply L.local_sink _ _ _ _ (hgood a none 6)
  intro j hj
  rw [L.transmit w hgood, hj, schedule_slot]

include L in
theorem Local.error_le (b : ℕ) :
    H.error (P.code b) ≤ (Fintype.card (Fin b × Option ι × Fin 7) : ℝ) * δ := by
  let e := fun q : Fin b × Option ι × Fin 7 =>
    P.test q.1 q.2.1 q.2.2 ⁻¹' L.bad q.2.1 q.2.2
  have hs : {w | (P.code b).decode (H.received (P.code b) w) ≠ w.1.1} ⊆ ⋃ q, e q := by
    intro w hw
    by_contra he
    apply hw
    apply L.success w
    exact fun a i t ht => he (Set.mem_iUnion.mpr ⟨(a,i,t), ht⟩)
  refine (measureReal_mono (μ := (P.code b).law) hs).trans
    ((measureReal_iUnion_fintype_le e).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro q _
  unfold e
  rw [(P.test_law _ _ _).measureReal_preimage (L.measurable _ _).nullMeasurableSet]
  exact L.small _ _

end Pipeline

/-- Six extra blocks cost at most ε in rate if the number of payloads
is chosen before the component error probabilities. -/
theorem pipeline_length (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, ∀ r : ℝ, R - ε / 2 ≤ r → R - ε ≤ (b : ℝ) / ((b : ℝ) + 6) * r := by
  obtain ⟨b, hb⟩ := exists_nat_gt (12 * R / ε)
  have hc := (div_lt_iff₀ he).mp hb
  refine ⟨b, fun r hr => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [he, hc, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]


/-- Offset six is the last transmission, including the optional branch. -/
def packetOffset {k : ℕ} : Node k (Fin k) → Fin 7
  | .rootA .. | .rootB .. | .rootW | .rootBranch => 1
  | .A .. | .B .. | .W => 2
  | .E .. | .X | .Y => 3
  | .J => 4
  | .H .. | .U .. | .L .. => 5
  | .D .. | .Lout .. | .Z | .branch => 6

end Networks.Exact

#print axioms Networks.Exact.Pipeline.Local.error_le
