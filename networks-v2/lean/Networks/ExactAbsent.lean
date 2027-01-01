import Networks.ExactAssemble

/-! The two isolated branch relays send fixed words when the branch is omitted. -/

noncomputable section
namespace Networks.Exact.PacketAssembly

open MeasureTheory ProbabilityTheory Letters.Channel Networks.Exact.Wiring
open scoped Classical

variable {k n : ℕ} {L : PacketLengths k} {R δ : ℝ}
variable {H : ScalarIC (Fin k)} {G : Gains k (Fin k)}
variable (T : BroadcastBooks H {G with branchToSink := 0} n L 0 R)
variable (B : AnalogBooks k n L 0) (h : L.privateLen ≤ L.parityLen)

local notation "N" => Node k (Fin k)
local notation "M" => Packet L 0

private def absentRelay (v : N) : (Fin 7 → Space n) → Space n :=
  if v = .rootBranch then fun _ => B.branchLink.tx.send 0
  else if v = .branch then fun _ => T.branchBook.send 0
  else relay T B h v

private def absentPipeline : Pipeline N M n :=
  { pipeline T B h with
    relay := absentRelay T B h
    peak_relay := by
      intro v y
      unfold absentRelay
      split
      · exact B.branchLink.tx.peak 0
      · split
        · exact T.branchBook.peak 0
        · exact (pipeline T B h).peak_relay v y
    measurable_relay := by
      intro v
      unfold absentRelay
      split
      · exact measurable_const
      · split
        · exact measurable_const
        · exact measurable_relay T B h v
    past := by
      intro v x y hxy
      unfold absentRelay
      split
      · rfl
      · split
        · rfl
        · exact (pipeline T B h).past v x y hxy }

private theorem emptyBranchBits (x : PayloadBits 0) : (0 : PayloadBits 0) = x := by
  funext i
  exact i.elim0

private theorem activeSource (v : N) (hr : v ≠ .rootBranch) :
    sourceGain G 0 v = sourceGain {G with branchToSink := 0} 1 v := by
  cases v <;> first | exact (hr rfl).elim | rfl

private theorem activeGain (v : N) (hb : v ≠ .branch) :
    gain H G 0 v = gain H {G with branchToSink := 0} 1 v := by
  cases v <;> first | exact (hb rfl).elim | (funext u; cases u <;> rfl)

private theorem activeEvent (v : N) (hb : v ≠ .branch) :
    B.event H G 0 h (some v) = B.event H {G with branchToSink := 0} 1 h (some v) := by
  cases v <;> first | exact (hb rfl).elim | rfl

private theorem absentSink :
    (sinkGain G 0 : N → ℚ) = sinkGain {G with branchToSink := 0} 1 := by
  funext v
  cases v <;> norm_num [sinkGain]

set_option maxHeartbeats 1000000 in
/-- Local coding for the channel with both branch vertices isolated. The
branch alphabet is the singleton of zero-length strings. -/
theorem localCoding_zero (T : BroadcastBooks H {G with branchToSink := 0} n L 0 R)
    (B : AnalogBooks k n L 0) (h : L.privateLen ≤ L.parityLen)
    (hbad : ∀ v, ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
      (B.event H G 0 h v) ≤ δ / 2)
    (htail : (stdGaussian (Space n)).real {z | ¬ ‖z‖ ≤ R * Real.sqrt n} ≤ δ / 2) :
    LocalCoding H G 0 n L 0 δ := by
  let tail : Set (Space n) := {z | ¬ ‖z‖ ≤ R * Real.sqrt n}
  have hm : MeasurableSet tail := (measurableSet_le measurable_norm measurable_const).compl
  refine ⟨absentPipeline T B h, rfl, ⟨⟨ideal T B h, fun v _ => B.event H G 0 h v ∪ Prod.snd ⁻¹' tail,
    fun v _ => (B.measurable_event H G 0 h v).union (measurable_snd hm), ?_, ?_, ?_⟩⟩⟩
  · intro v _
    refine (measureReal_union_le _ _).trans ?_
    rw [measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
    exact (add_le_add (hbad v) htail).trans (by linarith)
  · intro v x src tx z hsrc _ ht hs hp hz
    change absentRelay T B h v (fun s =>
      (sourceGain G 0 v : ℝ) • src s + netMix (tx s) (gain H G 0 v) + z s) =
      ideal T B h v x
    unfold absentRelay
    split
    · rename_i he
      subst v
      exact congrArg B.branchLink.tx.send (emptyBranchBits x.2)
    · rename_i hr
      split
      · rename_i he
        subst v
        exact congrArg T.branchBook.send (emptyBranchBits x.2)
      · rename_i hb
        rw [activeSource v hr, activeGain v hb]
        refine relay_correct T B h (g := 1) one_ne_zero v x src tx z hsrc ht hs hp
          (fun s => not_not.mp fun he => hz s (Or.inr he)) ?_
        intro s he
        apply hz s
        exact Or.inl (by rw [activeEvent B h v hb]; exact he)
  · intro x tx z ht hz
    change T.sink.read (netMix tx (sinkGain G 0) + z) = x
    have d : (fun t i => tx (.D t i)) = fun t i => (T.dBook i).send (packetCoherent x t i) :=
      funext fun t => funext fun i => ht (.D t i) rfl
    have l : (fun t i => tx (.Lout t i)) = fun t i => (T.lBook i).send (packetBypass x t i) :=
      funext fun t => funext fun i => ht (.Lout t i) rfl
    rw [absentSink, mix_sink', ite_eq_right (one_ne_zero : (1 : ℚ) ≠ 0), d, l,
      ht .Z rfl, ht .branch rfl]
    exact T.sink_ok x h z (not_not.mp fun he => hz (Or.inr he))

end Networks.Exact.PacketAssembly

#print axioms Networks.Exact.PacketAssembly.localCoding_zero
