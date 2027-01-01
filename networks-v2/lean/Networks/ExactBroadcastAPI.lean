import Networks.ExactDigital
import Networks.Digital

/-! Separated digital books, with one shared waveform for each broadcast. -/

noncomputable section
namespace Networks.Exact

open Letters.Channel
open scoped BigOperators Classical

namespace PacketLengths
variable {k : ℕ} (L : PacketLengths k)

abbrev GateA (i : Fin k) := PayloadBits (L.core i) × PayloadBits (L.a - L.core i)
abbrev GateB (i : Fin k) := PayloadBits (L.d - L.core i) × PayloadBits (L.core i)
abbrev GateD (i : Fin k) := PayloadBits (L.core i) × PayloadBits (L.d - L.core i)
abbrev GateL (i : Fin k) := PayloadBits (L.a - L.core i) × PayloadBits (L.core i)
abbrev GateZ := PayloadBits L.privateLen × PayloadBits L.freshLen

end PacketLengths

open Parity (Tx Rx coreRadius)
open Parity.Digital (Label)

variable {k n : ℕ}

abbrev XIndex (k : ℕ) := Option (Fin k × Fin k)
abbrev UIndex (k : ℕ) := Option (Option (Fin k))
abbrev SinkIndex (k : ℕ) := Option (Option (Bool × Fin k × Fin k))

def xGains (G : Gains k (Fin k)) : XIndex k → ℚ :=
  fun j => j.elim G.WtoX fun v => G.BtoX v.1 v.2

def uGains (G : Gains k (Fin k)) (t i : Fin k) : UIndex k → ℚ :=
  fun j => j.elim (G.WtoU t i) fun x => x.elim (G.JtoU t i) (G.BtoU t i)

def sinkGains (G : Gains k (Fin k)) : SinkIndex k → ℚ :=
  fun j => j.elim G.branchToSink fun x => x.elim G.ZtoSink fun t =>
    if t.1 then G.DtoSink t.2.1 t.2.2 else G.LoutToSink t.2.1 t.2.2

def broadcastToX (G : Gains k (Fin k)) (w : Space n) (b : Fin k → Fin k → Space n) :
    Space n :=
  ∑ j : XIndex k, (xGains G j : ℝ) • (j.elim w fun v => b v.1 v.2)

def broadcastToU (G : Gains k (Fin k)) (t i : Fin k) (w j : Space n)
    (b : Fin k → Space n) : Space n :=
  ∑ a ∈ (Finset.univ : Finset (UIndex k)).erase (some (some t)),
    (uGains G t i a : ℝ) • (a.elim w fun s => s.elim j b)

def broadcastToSink (G : Gains k (Fin k)) (d l : Fin k → Fin k → Space n)
    (z br : Space n) : Space n :=
  ∑ j : SinkIndex k, (sinkGains G j : ℝ) •
    (j.elim br fun x => x.elim z fun t => if t.1 then d t.2.1 t.2.2 else l t.2.1 t.2.2)

/-- The transmitter sends zero outside the active interval of the pipeline. -/
def quiet {α : Type} (T : Tx α n) (x : Option α) : Space n := x.elim 0 T.send

@[simp] theorem quiet_none {α : Type} (T : Tx α n) : quiet T none = 0 := rfl
@[simp] theorem quiet_some {α : Type} (T : Tx α n) (x : α) : quiet T (some x) = T.send x := rfl

/-- Every label embeds in the same separated alphabet. -/
structure BroadcastLabels (L : PacketLengths k) (branch N : ℕ) where
  src : Label N (L.Message k × PayloadBits branch)
  a : (i : Fin k) → Label N (L.GateA i)
  b : (i : Fin k) → Label N (L.GateB i)
  w : Label N L.Common
  j : Label N (PayloadBits L.privateLen)
  d : (i : Fin k) → Label N (L.GateD i)
  l : (i : Fin k) → Label N (L.GateL i)
  z : Label N L.GateZ
  branch : Label N (PayloadBits branch)

/-- The residual bound allows concurrent analog transmissions. At U, the
row's own B relay is absent. Any of the other incoming broadcasts may be
silent in a startup or flush block. -/
structure BroadcastBooks (H : ScalarIC (Fin k)) (G : Gains k (Fin k))
    (n : ℕ) (L : PacketLengths k) (branch : ℕ) (R : ℝ) where
  src : Tx (L.Message k × PayloadBits branch) n
  aBook : (i : Fin k) → Tx (L.GateA i) n
  bBook : (i : Fin k) → Tx (L.GateB i) n
  wBook : Tx L.Common n
  jBook : Tx (PayloadBits L.privateLen) n
  dBook : (i : Fin k) → Tx (L.GateD i) n
  lBook : (i : Fin k) → Tx (L.GateL i) n
  zBook : Tx L.GateZ n
  branchBook : Tx (PayloadBits branch) n
  root : Rx (L.Message k × PayloadBits branch) n
  toE : Fin k → (i : Fin k) → Rx (L.GateA i) n
  pair : Fin k → (i : Fin k) → Rx (L.GateA i × L.GateB i) n
  toX : Rx (L.Common × (Fin k → (i : Fin k) → L.GateB i)) n
  toY : Rx L.Common n
  toJ : Rx L.Common n
  peelJ : Rx (Space n) n
  storeU : (t i : Fin k) →
    Rx (L.Common × (({s : Fin k // s ≠ t} → L.GateB i) × PayloadBits L.privateLen)) n
  peelU : Fin k → Fin k → Rx (Space n) n
  sink : Rx (L.Message k × PayloadBits branch) n
  root_ok : ∀ x z, ‖z‖ ≤ R * Real.sqrt n → root.read ((G.source : ℝ) • src.send x + z) = x
  e_ok : ∀ t i x z, ‖z‖ ≤ R * Real.sqrt n →
    (toE t i).read ((G.AtoE t i : ℝ) • (aBook i).send x + z) = x
  pair_ok : ∀ t i x y z, ‖z‖ ≤ R * Real.sqrt n →
    (pair t i).read ((G.AtoHL t i : ℝ) • (aBook i).send x +
      (G.BtoHL t i : ℝ) • (bBook i).send y + z) = (x, y)
  x_ok : ∀ w b z, ‖z‖ ≤ R * Real.sqrt n →
    toX.read (broadcastToX G (wBook.send w) (fun t i => (bBook i).send (b t i)) + z) = (w, b)
  y_ok : ∀ w z, ‖z‖ ≤ R * Real.sqrt n → toY.read ((G.WtoY : ℝ) • wBook.send w + z) = w
  j_ok : ∀ w x z, ‖x‖ ^ 2 ≤ (n : ℝ) → ‖z‖ ≤ R * Real.sqrt n →
    toJ.read ((G.l : ℝ) • x + (G.WtoJ : ℝ) • wBook.send w + z) = w
  peelJ_ok : ∀ w x z, ‖x‖ ^ 2 ≤ (n : ℝ) → ‖z‖ ≤ R * Real.sqrt n →
    peelJ.read ((G.l : ℝ) • x + (G.WtoJ : ℝ) • quiet wBook w + z) = (G.l : ℝ) • x + z
  storeU_ok : ∀ t i w p (b : Fin k → Option (L.GateB i)) z, ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
    let x := (storeU t i).read
      (broadcastToU G t i (quiet wBook w) (quiet jBook p) (fun s => quiet (bBook i) (b s)) + z)
    (∀ a, w = some a → x.1 = a) ∧
    (∀ s : {s : Fin k // s ≠ t}, ∀ c, b s.val = some c → x.2.1 s = c) ∧
    (∀ a, p = some a → x.2.2 = a)
  peelU_ok : ∀ t i w p (b : Fin k → Option (L.GateB i)) z, ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
    (peelU t i).read
      (broadcastToU G t i (quiet wBook w) (quiet jBook p) (fun s => quiet (bBook i) (b s)) + z) = z
  sink_ok : ∀ x (h : L.privateLen ≤ L.parityLen) z, ‖z‖ ≤ R * Real.sqrt n →
    sink.read (broadcastToSink G
      (fun t i => (dBook i).send ((x.1.1 t i).1.1, (x.1.1 t i).2.1))
      (fun t i => (lBook i).send ((x.1.1 t i).1.2, (x.1.1 t i).2.2))
      (zBook.send (L.privateIndex h (L.parityIndex (L.extras x.1.1)) x.1.2.1, x.1.2.2))
      (branchBook.send x.2) + z) = x

end Networks.Exact
