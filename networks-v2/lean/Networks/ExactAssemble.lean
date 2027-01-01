import Networks.ExactAssembleMaps
import Networks.ExactMixBroadcast

/-! Local correctness of the exact relay code with concurrent packets. -/

noncomputable section
namespace Networks.Exact.PacketAssembly

open MeasureTheory ProbabilityTheory Letters.Channel Networks.Exact.Wiring
open scoped Classical

variable {k n branch : ℕ} {L : PacketLengths k} {R δ : ℝ}
variable {H : ScalarIC (Fin k)} {G : Gains k (Fin k)} {g : ℚ}
variable (T : BroadcastBooks H G n L branch R) (B : AnalogBooks k n L branch)
variable (h : L.privateLen ≤ L.parityLen)

local notation "N" => Node k (Fin k)
local notation "M" => Packet L branch

private theorem quiet_of_ideal {α : Type} (book : Parity.Tx α n) (label : M → α)
    (x : Space n) (hx : x = 0 ∨ ∃ y, x = book.send (label y)) :
    ∃ a : Option α, x = quiet book a := by
  rcases hx with hx | ⟨y, hy⟩
  · exact ⟨none, hx⟩
  · exact ⟨some (label y), hy⟩

private theorem correctJ (x : M) (tx : Fin 7 → N → Space n) (z : Fin 7 → Space n)
    (hW : tx 2 .W = ideal T B h .W x) (hX : tx 3 .X = ideal T B h .X x)
    (hs : tx 3 .W = 0 ∨ ∃ y, tx 3 .W = ideal T B h .W y)
    (hp : ∀ u, ‖tx u .X‖ ^ 2 ≤ (n : ℝ)) (hz : ∀ u, ‖z u‖ ≤ R * Real.sqrt n)
    (hok : (x, z 3) ∉ B.event H G g h (some .J)) :
    relay T B h .J (fun u => netMix (tx u) (gain H G g .J) + z u) = ideal T B h .J x := by
  obtain ⟨w, hw⟩ := quiet_of_ideal T.wBook (packetCommon h) _ hs
  have hw2 : T.toJ.read (netMix (tx 2) (gain H G g .J) + z 2) = packetCommon h x := by
    rw [mix_J, hW]
    exact T.j_ok _ _ _ (hp 2) (hz 2)
  have hc : T.peelJ.read (netMix (tx 3) (gain H G g .J) + z 3) =
      (G.l : ℝ) • B.X.send (packetPrivate h x, packetFresh x) + z 3 := by
    rw [mix_J, hw]
    exact (T.peelJ_ok w _ _ (hp 3) (hz 3)).trans (by rw [hX]; rfl)
  simp only [relay, ideal, hw2, hc]
  exact congrArg T.jBook.send (not_ne_iff.mp hok)

set_option maxHeartbeats 1000000 in
private theorem correctU (t i : Fin k) (x : M)
    (tx : Fin 7 → N → Space n) (z : Fin 7 → Space n)
    (ht : ∀ v, level v < level (.U t i) → tx (packetOffset v) v = ideal T B h v x)
    (hs : ∀ u v, level v < level (.U t i) → tx u v = 0 ∨ ∃ y, tx u v = ideal T B h v y)
    (hp : ∀ u v, ‖tx u v‖ ^ 2 ≤ (n : ℝ)) (hz : ∀ u, ‖z u‖ ≤ R * Real.sqrt n)
    (hok : (x, z 3) ∉ B.event H G g h (some (.U t i))) :
    relay T B h (.U t i) (fun u => netMix (tx u) (gain H G g (.U t i)) + z u) =
      ideal T B h (.U t i) x := by
  let y (u : Fin 7) := netMix (tx u) (gain H G g (.U t i)) + z u
  let residual (u : Fin 7) := H.signal (fun j => tx u (.E t j)) i + z u
  have hr (u) : ‖residual u‖ ≤ Parity.coreRadius H i R * Real.sqrt n :=
    Parity.core_residual H i _ _ (fun j => hp u (.E t j)) (hz u)
  have observe (u) : y u =
      broadcastToU G t i (tx u .W) (tx u .J) (fun s => tx u (.B s i)) + residual u := by
    unfold y residual
    rw [mix_U', add_comm (H.signal _ _), add_assoc]
  have hw (u) : ∃ w, tx u .W = quiet T.wBook w :=
    quiet_of_ideal T.wBook (packetCommon h) _ (hs u .W (by simp [level]))
  have hj (u) : ∃ p, tx u .J = quiet T.jBook p :=
    quiet_of_ideal T.jBook (packetPrivate h) _ (hs u .J (by simp [level]))
  have hb (u) (s : Fin k) : ∃ b, tx u (.B s i) = quiet (T.bBook i) b :=
    quiet_of_ideal (T.bBook i) (fun q => (q.1.1 s i).2) _ (hs u (.B s i) (by simp [level]))
  choose w hw using hw
  choose p hp' using hj
  choose b hb using hb
  have eq2 : y 2 = broadcastToU G t i (quiet T.wBook (some (packetCommon h x)))
      (quiet T.jBook (p 2)) (fun s => quiet (T.bBook i) (some (x.1.1 s i).2)) + residual 2 := by
    have eqW : tx 2 .W = quiet T.wBook (some (packetCommon h x)) :=
      ht .W (by simp [level])
    rw [observe, eqW, hp' 2]
    have hB : (fun s => tx 2 (.B s i)) = fun s => quiet (T.bBook i) (some (x.1.1 s i).2) :=
      funext fun s => ht (.B s i) (by simp [level])
    rw [hB]
  have eq3 : y 3 = broadcastToU G t i (quiet T.wBook (w 3)) (quiet T.jBook (p 3))
      (fun s => quiet (T.bBook i) (b 3 s)) + residual 3 := by
    rw [observe, hw 3, hp' 3, funext (hb 3)]
  have eq4 : y 4 = broadcastToU G t i (quiet T.wBook (w 4))
      (quiet T.jBook (some (packetPrivate h x))) (fun s => quiet (T.bBook i) (b 4 s)) +
        residual 4 := by
    have eqJ : tx 4 .J = quiet T.jBook (some (packetPrivate h x)) :=
      ht .J (by simp [level])
    rw [observe, hw 4, eqJ, funext (hb 4)]
  have gotW : ((T.storeU t i).read (y 2)).1 = packetCommon h x := by
    rw [eq2]
    exact (T.storeU_ok t i _ _ _ _ (hr 2)).1 _ rfl
  have gotB : ((T.storeU t i).read (y 2)).2.1 = fun s => (x.1.1 s.val i).2 := by
    funext s
    rw [eq2]
    exact (T.storeU_ok t i _ _ _ _ (hr 2)).2.1 s _ rfl
  have gotJ : ((T.storeU t i).read (y 4)).2.2 = packetPrivate h x := by
    rw [eq4]
    exact (T.storeU_ok t i _ _ _ _ (hr 4)).2.2 _ rfl
  have gotV : (B.dec i).read ((T.peelU t i).read (y 3)) = (x.1.1 t i).1.1 := by
    rw [eq3, T.peelU_ok _ _ _ _ _ _ (hr 3)]
    have he : (fun j => tx 3 (.E t j)) = fun j => (B.enc j).send (x.1.1 t j).1.1 :=
      funext fun j => ht (.E t j) (by simp [level])
    unfold residual
    rw [he]
    exact not_ne_iff.mp hok
  change sendU B h t i ((B.dec i).read ((T.peelU t i).read (y 3)))
    ((T.storeU t i).read (y 2)).1 ((T.storeU t i).read (y 2)).2.1
    ((T.storeU t i).read (y 4)).2.2 = _
  rw [gotV, gotW, gotB, gotJ]
  exact congrArg (fun extra => (B.coherent t i).tx.send ((x.1.1 t i).1.1, extra))
    (L.recoverExtra_indices h (L.extras x.1.1) x.1.2.1 x.1.2.2 t i)

set_option maxHeartbeats 1000000 in
/-- Correct decoding of one packet with the branch present. -/
theorem relay_correct (hg : g ≠ 0) (v : N) (x : M) (src : Fin 7 → Space n)
    (tx : Fin 7 → N → Space n) (z : Fin 7 → Space n)
    (hsrc : src 0 = T.src.send x)
    (ht : ∀ u, level u < level v → tx (packetOffset u) u = ideal T B h u x)
    (hs : ∀ s u, level u < level v → tx s u = 0 ∨ ∃ y, tx s u = ideal T B h u y)
    (hp : ∀ s u, ‖tx s u‖ ^ 2 ≤ (n : ℝ))
    (hz : ∀ s, ‖z s‖ ≤ R * Real.sqrt n)
    (hok : ∀ s, (x, z s) ∉ B.event H G g h (some v)) :
    relay T B h v (fun s => (sourceGain G g v : ℝ) • src s +
      netMix (tx s) (gain H G g v) + z s) = ideal T B h v x := by
  have onSlot (u : N) (s : Fin 7) (hd : packetOffset u = s) (hl : level u < level v) :
      tx s u = ideal T B h u x := hd ▸ ht u hl
  cases v with
  | rootA t i | rootB t i | rootW | rootBranch =>
    simp only [relay, ideal, sourceGain, ite_eq_right hg, mix_rootA, mix_rootB, mix_rootW,
      mix_rootBranch, add_zero, hsrc, T.root_ok _ _ (hz 0)]
  | A t i =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_A,
      onSlot (.rootA t i) 1 rfl (by simp [level])]
    exact congrArg (T.aBook i).send (not_ne_iff.mp (hok 1))
  | B t i =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_B,
      onSlot (.rootB t i) 1 rfl (by simp [level])]
    exact congrArg (T.bBook i).send (not_ne_iff.mp (hok 1))
  | W =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_W,
      onSlot .rootW 1 rfl (by simp [level])]
    exact congrArg T.wBook.send (not_ne_iff.mp (hok 1))
  | E t i =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_E,
      onSlot (.A t i) 2 rfl (by simp [level]), T.e_ok _ _ _ _ (hz 2)]
  | X =>
    have hB : (fun t i => tx 2 (.B t i)) =
        fun t i => (T.bBook i).send (x.1.1 t i).2 :=
      funext fun t => funext fun i => onSlot (.B t i) 2 rfl (by simp [level])
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_X',
      hB, onSlot .W 2 rfl (by simp [level]), T.x_ok _ _ _ (hz 2)]
    rfl
  | Y =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_Y,
      onSlot .W 2 rfl (by simp [level]), T.y_ok _ _ (hz 2)]
    rfl
  | J =>
    simp only [sourceGain, Rat.cast_zero, zero_smul, zero_add]
    exact correctJ T B h x tx z (onSlot .W 2 rfl (by simp [level]))
      (onSlot .X 3 rfl (by simp [level])) (hs 3 .W (by simp [level])) (fun s => hp s .X) hz (hok 3)
  | H t i | L t i =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_H, mix_L,
      onSlot (.A t i) 2 rfl (by simp [level]), onSlot (.B t i) 2 rfl (by simp [level]),
      T.pair_ok _ _ _ _ _ (hz 2)]
    rfl
  | U t i =>
    simp only [sourceGain, Rat.cast_zero, zero_smul, zero_add]
    exact correctU T B h t i x tx z ht hs hp hz (hok 3)
  | D t i =>
    have hs (w : Space n) : ((G.dg : ℝ) / 2) • (w + w) = (G.dg : ℝ) • w := by module
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_D,
      onSlot (.H t i) 5 rfl (by simp [level]), onSlot (.U t i) 5 rfl (by simp [level]), hs]
    exact congrArg (T.dBook i).send (not_ne_iff.mp (hok 5))
  | Lout t i =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_Lout,
      onSlot (.L t i) 5 rfl (by simp [level])]
    exact congrArg (T.lBook i).send (not_ne_iff.mp (hok 5))
  | Z =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_Z,
      onSlot .X 3 rfl (by simp [level]), onSlot .Y 3 rfl (by simp [level])]
    exact congrArg T.zBook.send (not_ne_iff.mp (hok 3))
  | branch =>
    simp only [relay, ideal, sourceGain, Rat.cast_zero, zero_smul, zero_add, mix_branch,
      onSlot .rootBranch 1 rfl (by simp [level])]
    exact congrArg T.branchBook.send (not_ne_iff.mp (hok 1))

include T in
set_option maxHeartbeats 1000000 in
/-- The only stochastic tests are the Gaussian norm at every observation
and the ideal analogue errors. They use the noise of the original receiver. -/
theorem localCoding (hg : g ≠ 0)
    (hbad : ∀ v, ((Letters.Fano.uniform M).prod (stdGaussian (Space n))).real
      (B.event H G g h v) ≤ δ / 2)
    (htail : (stdGaussian (Space n)).real {z | ¬ ‖z‖ ≤ R * Real.sqrt n} ≤ δ / 2) :
    LocalCoding H G g n L branch δ := by
  let tail : Set (Space n) := {z | ¬ ‖z‖ ≤ R * Real.sqrt n}
  have hm : MeasurableSet tail := (measurableSet_le measurable_norm measurable_const).compl
  refine ⟨pipeline T B h, rfl, ⟨⟨ideal T B h, fun v _ => B.event H G g h v ∪ Prod.snd ⁻¹' tail,
    fun v _ => (B.measurable_event H G g h v).union (measurable_snd hm), ?_, ?_, ?_⟩⟩⟩
  · intro v _
    refine (measureReal_union_le _ _).trans ?_
    rw [measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
    exact (add_le_add (hbad v) htail).trans (by linarith)
  · intro v x src tx z hsrc _ ht hs hp hz
    exact relay_correct T B h hg v x src tx z hsrc ht hs hp
      (fun s => not_not.mp fun he => hz s (Or.inr he))
      (fun s he => hz s (Or.inl he))
  · intro x tx z ht hz
    change T.sink.read (netMix tx (sinkGain G g) + z) = x
    have d : (fun t i => tx (.D t i)) = fun t i => (T.dBook i).send (packetCoherent x t i) :=
      funext fun t => funext fun i => ht (.D t i) rfl
    have l : (fun t i => tx (.Lout t i)) = fun t i => (T.lBook i).send (packetBypass x t i) :=
      funext fun t => funext fun i => ht (.Lout t i) rfl
    rw [mix_sink', ite_eq_right hg, d, l, ht .Z rfl, ht .branch rfl]
    exact T.sink_ok x h z (not_not.mp fun he => hz (Or.inr he))

end Networks.Exact.PacketAssembly

#print axioms Networks.Exact.PacketAssembly.localCoding
