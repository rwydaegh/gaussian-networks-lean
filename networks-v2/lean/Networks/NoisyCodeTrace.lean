import Networks.NoisyCode

/-!
Run the channel by chronological blocks and identify the resulting
trajectory with the scalar operational channel, sample by sample.
-/

noncomputable section

namespace Networks.NoisyCode

open Letters.Channel MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] {L : ι → ℕ} {b n m : ℕ}

abbrev Noise (ι : Type) (n : ℕ) := (ι → Space n) × Space n
abbrev BlockSample (ι : Type) (b n m : ℕ) := Fin (m + 1) × (Fin (b + 1) → Noise ι n)

namespace Book

variable (B : Book ι L b n m) (T : Rule ι b n) (H : FullRelayChannel ι)

def obsBlock (a : Fin (m + 1)) (j : Fin (b + 1)) (r : Row L)
    (z : Noise ι n) (i : ι) : Space n :=
  (H.source i : ℝ) • B.source j a + (∑ k, (H.gain i k : ℝ) • B.relay j k (r k)) + z.1 i

def sinkBlock (a : Fin (m + 1)) (j : Fin (b + 1)) (r : Row L)
    (z : Noise ι n) : Space n :=
  (H.direct : ℝ) • B.source j a + (∑ i, (H.sink i : ℝ) • B.relay j i (r i)) + z.2

def next (a : Fin (m + 1)) (j : Fin (b + 1)) (r : Row L)
    (z : Noise ι n) : Row L :=
  fun i => B.select T j i (r i) (B.obsBlock H a j r z i)

def simState (w : BlockSample ι b n m) : (k : ℕ) → k ≤ b + 1 → Row L
  | 0, _ => fun _ => 0
  | k + 1, hk => B.next T H w.1 ⟨k, Nat.lt_of_succ_le hk⟩
      (simState w k (Nat.le_of_succ_le hk)) (w.2 ⟨k, Nat.lt_of_succ_le hk⟩)

def simPath (w : BlockSample ι b n m) : Path L b :=
  fun j => B.simState T H w (j.val + 1) j.isLt

def simReceive (w : BlockSample ι b n m) (j : Fin (b + 1)) : Space n :=
  B.sinkBlock H w.1 j (previous (B.simPath T H w) j) (w.2 j)

@[simp] theorem previous_simPath (w : BlockSample ι b n m) (j : Fin (b + 1)) :
    previous (B.simPath T H w) j = B.simState T H w j.val j.isLt.le := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [simPath]

theorem simPath_eq_next (w : BlockSample ι b n m) (j : Fin (b + 1)) :
    B.simPath T H w j = B.next T H w.1 j (previous (B.simPath T H w) j) (w.2 j) := by
  rw [previous_simPath, simPath, simState]

/-- The operational sample is the same message and the same noise
coordinates, arranged into one word for each receiver. -/
def packSample (T : Rule ι b n) (w : BlockSample ι b n m) : (B.code T).Sample :=
  ((w.1, fun i => packBlock (fun j => (w.2 j).1 i)),
    packBlock (fun j => (w.2 j).2))

private theorem split_transmit (w : BlockSample ι b n m) (j : Fin (b + 1)) (i : ι) :
    splitBlock j (H.toRelayChannel.transmit (B.code T) i (B.packSample T w).1) =
      B.relay j i (B.localState T i (fun s => splitBlock s
        (H.toRelayChannel.observed (B.code T) i (B.packSample T w).1))
        j.val j.isLt.le) := by
  rw [H.toRelayChannel.transmit_eq]
  exact splitBlock_packBlock _ _

private theorem split_observed (w : BlockSample ι b n m) (j : Fin (b + 1)) (i : ι) :
    splitBlock j (H.toRelayChannel.observed (B.code T) i (B.packSample T w).1) =
      B.obsBlock H w.1 j (fun k => B.localState T k (fun s => splitBlock s
        (H.toRelayChannel.observed (B.code T) k (B.packSample T w).1))
        j.val j.isLt.le) (w.2 j) i := by
  nth_rw 1 [RelayChannel.observed]
  unfold obsBlock
  simp only [map_add, map_smul, map_sum, B.split_transmit T H w j]
  change ((H.source i : ℚ) : ℝ) • splitBlock j (packBlock (fun s => B.source s w.1)) +
    _ + splitBlock j (packBlock (fun s => (w.2 s).1 i)) = _
  rw [splitBlock_packBlock, splitBlock_packBlock]

private theorem simState_eq_localState (w : BlockSample ι b n m)
    (k : ℕ) (hk : k ≤ b + 1) (i : ι) :
    B.simState T H w k hk i = B.localState T i (fun s => splitBlock s
      (H.toRelayChannel.observed (B.code T) i (B.packSample T w).1)) k hk := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [simState, localState, next, B.split_observed T H w]
    have hrow :
        B.simState T H w k (Nat.le_of_succ_le hk) = fun v => B.localState T v
          (fun s => splitBlock s
            (H.toRelayChannel.observed (B.code T) v (B.packSample T w).1))
          k (Nat.le_of_succ_le hk) := funext (ih _)
    rw [hrow]

/-- Each observed relay block equals the block simulation driven by the
actual previous compression row. -/
theorem operational_observed (w : BlockSample ι b n m) (j : Fin (b + 1)) (i : ι) :
    splitBlock j (H.toRelayChannel.observed (B.code T) i (B.packSample T w).1) =
      B.obsBlock H w.1 j (previous (B.simPath T H w) j) (w.2 j) i := by
  rw [B.split_observed T H w, previous_simPath]
  congr 1
  funext k
  exact (B.simState_eq_localState T H w _ _ k).symm

/-- The block words transmitted by the operational relays are precisely
the entries selected by the simulation. -/
theorem operational_transmit (w : BlockSample ι b n m) (j : Fin (b + 1)) (i : ι) :
    splitBlock j (H.toRelayChannel.transmit (B.code T) i (B.packSample T w).1) =
      B.relay j i (previous (B.simPath T H w) j i) := by
  rw [B.split_transmit T H w, previous_simPath, B.simState_eq_localState T H w]

/-- The chronological sink simulation gives the actual received word. -/
theorem operational_received (w : BlockSample ι b n m) (j : Fin (b + 1)) :
    splitBlock j (H.received (B.code T) (B.packSample T w)) = B.simReceive T H w j := by
  unfold FullRelayChannel.received FullRelayChannel.signal RelayChannel.signal simReceive sinkBlock
  simp only [map_add, map_smul, map_sum, B.operational_transmit T H w]
  change ((H.direct : ℚ) : ℝ) • splitBlock j (packBlock (fun s => B.source s w.1)) +
    _ + splitBlock j (packBlock (fun s => (w.2 s).2)) = _
  rw [splitBlock_packBlock, splitBlock_packBlock]

theorem operational_decode (w : BlockSample ι b n m) :
    (B.code T).decode (H.received (B.code T) (B.packSample T w)) =
      B.decodeBlocks T (B.simReceive T H w) := by
  change B.decodeBlocks T (fun j => splitBlock j
    (H.received (B.code T) (B.packSample T w))) = _
  simp only [B.operational_received T H w]

end Book
end Networks.NoisyCode
