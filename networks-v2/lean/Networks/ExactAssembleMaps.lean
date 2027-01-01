import Networks.ExactBroadcastAPI
import Networks.ExactLocalAPI

/-!
Relay maps for the seven-block schedule. J and U use separate observations
to read their packet's indices and subtract other packets' broadcasts.
-/

noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel
open scoped Classical

variable {k n branch : ℕ} {L : PacketLengths k} {R : ℝ}
variable {H : ScalarIC (Fin k)} {G : Gains k (Fin k)}

namespace PacketAssembly

variable (T : BroadcastBooks H G n L branch R) (B : AnalogBooks k n L branch)
variable (h : L.privateLen ≤ L.parityLen)

def ideal : Node k (Fin k) → Packet L branch → Space n
  | .rootA t i, x => (B.gateA t i).tx.send (x.1.1 t i).1
  | .rootB t i, x => (B.gateB t i).tx.send (x.1.1 t i).2
  | .rootW, x => B.common.tx.send (packetCommon h x)
  | .rootBranch, x => B.branchLink.tx.send x.2
  | .A t i, x => (T.aBook i).send (x.1.1 t i).1
  | .B t i, x => (T.bBook i).send (x.1.1 t i).2
  | .W, x => T.wBook.send (packetCommon h x)
  | .E t i, x => (B.enc i).send (x.1.1 t i).1.1
  | .X, x => B.X.send (packetPrivate h x, packetFresh x)
  | .Y, x => B.Y.send (packetFresh x)
  | .J, x => T.jBook.send (packetPrivate h x)
  | .H t i, x | .U t i, x => (B.coherent t i).tx.send (packetCoherent x t i)
  | .L t i, x => (B.bypass t i).tx.send (packetBypass x t i)
  | .D t i, x => (T.dBook i).send (packetCoherent x t i)
  | .Lout t i, x => (T.lBook i).send (packetBypass x t i)
  | .Z, x => T.zBook.send (packetPrivate h x, packetFresh x)
  | .branch, x => T.branchBook.send x.2

def sendX (q : L.Common × (Fin k → (i : Fin k) → L.GateB i)) : Space n :=
  B.X.send (L.privateIndex h (L.parityIndex (fun t i => (q.2 t i).1)) q.1.2.1, q.1.2.2)

def sendU (t i : Fin k) (v : PayloadBits (L.core i))
    (w : L.Common) (bs : {s : Fin k // s ≠ t} → L.GateB i)
    (p : PayloadBits L.privateLen) : Space n :=
  (B.coherent t i).tx.send (v, L.recoverExtra t i (L.decodeParity h w p) (fun s => (bs s).1))

def relay (v : Node k (Fin k)) (y : Fin 7 → Space n) : Space n :=
  match v with
  | .rootA t i => (B.gateA t i).tx.send (((T.root.read (y 0)).1.1 t i).1)
  | .rootB t i => (B.gateB t i).tx.send (((T.root.read (y 0)).1.1 t i).2)
  | .rootW => B.common.tx.send (packetCommon h (T.root.read (y 0)))
  | .rootBranch => B.branchLink.tx.send (T.root.read (y 0)).2
  | .A t i => (T.aBook i).send ((B.gateA t i).rx.read (y 1))
  | .B t i => (T.bBook i).send ((B.gateB t i).rx.read (y 1))
  | .W => T.wBook.send (B.common.rx.read (y 1))
  | .E t i => (B.enc i).send ((T.toE t i).read (y 2)).1
  | .X => sendX B h (T.toX.read (y 2))
  | .Y => B.Y.send (T.toY.read (y 2)).2.2
  | .J => T.jBook.send (B.J.read ((T.toJ.read (y 2)).2.2, T.peelJ.read (y 3)))
  | .H t i =>
    let q := (T.pair t i).read (y 2)
    (B.coherent t i).tx.send (q.1.1, q.2.1)
  | .L t i =>
    let q := (T.pair t i).read (y 2)
    (B.bypass t i).tx.send (q.1.2, q.2.2)
  | .U t i =>
    let q := (T.storeU t i).read (y 2)
    let p := ((T.storeU t i).read (y 4)).2.2
    let v := (B.dec i).read ((T.peelU t i).read (y 3))
    sendU B h t i v q.1 q.2.1 p
  | .D t i => (T.dBook i).send ((B.coherent t i).rx.read (y 5))
  | .Lout t i => (T.lBook i).send ((B.bypass t i).rx.read (y 5))
  | .Z => T.zBook.send (B.Z.read (y 3))
  | .branch => T.branchBook.send (B.branchLink.rx.read (y 1))

private theorem measurable_readAt {α : Type} [MeasurableSpace α] (rx : Parity.Rx α n)
    (t : Fin 7) : Measurable (fun y : Fin 7 → Space n => rx.read (y t)) :=
  rx.meas.comp (measurable_pi_apply t)

private theorem measurable_mapRead {α β : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) (rx : Parity.Rx α n)
    (t : Fin 7) : Measurable (fun y : Fin 7 → Space n => f (rx.read (y t))) :=
  (measurable_of_finite f).comp (measurable_readAt rx t)

set_option maxHeartbeats 1000000 in
theorem measurable_relay (v : Node k (Fin k)) : Measurable (relay T B h v) := by
  cases v with
  | rootA t i =>
    exact measurable_mapRead (fun x => (B.gateA t i).tx.send (x.1.1 t i).1) T.root 0
  | rootB t i =>
    exact measurable_mapRead (fun x => (B.gateB t i).tx.send (x.1.1 t i).2) T.root 0
  | rootW => exact measurable_mapRead (fun x => B.common.tx.send (packetCommon h x)) T.root 0
  | rootBranch => exact measurable_mapRead (fun x => B.branchLink.tx.send x.2) T.root 0
  | A t i => exact measurable_mapRead (T.aBook i).send (B.gateA t i).rx 1
  | B t i => exact measurable_mapRead (T.bBook i).send (B.gateB t i).rx 1
  | W => exact measurable_mapRead T.wBook.send B.common.rx 1
  | E t i => exact measurable_mapRead (fun q => (B.enc i).send q.1) (T.toE t i) 2
  | X => exact measurable_mapRead (sendX B h) T.toX 2
  | Y => exact measurable_mapRead (fun w => B.Y.send w.2.2) T.toY 2
  | J =>
    exact (measurable_of_finite T.jBook.send).comp (B.J.meas.comp
      ((measurable_mapRead (fun w => w.2.2) T.toJ 2).prodMk (measurable_readAt T.peelJ 3)))
  | H t i =>
    exact measurable_mapRead (fun q => (B.coherent t i).tx.send (q.1.1, q.2.1)) (T.pair t i) 2
  | L t i =>
    exact measurable_mapRead (fun q => (B.bypass t i).tx.send (q.1.2, q.2.2)) (T.pair t i) 2
  | U t i =>
    let f := fun (q : PayloadBits (L.core i) ×
        ((L.Common × (({s : Fin k // s ≠ t} → L.GateB i) × PayloadBits L.privateLen)) ×
          PayloadBits L.privateLen)) =>
      sendU B h t i q.1 q.2.1.1 q.2.1.2.1 q.2.2
    exact (measurable_of_finite f).comp (((B.dec i).meas.comp
      (measurable_readAt (T.peelU t i) 3)).prodMk
      ((measurable_readAt (T.storeU t i) 2).prodMk
        (measurable_mapRead (fun q => q.2.2) (T.storeU t i) 4)))
  | D t i => exact measurable_mapRead (T.dBook i).send (B.coherent t i).rx 5
  | Lout t i => exact measurable_mapRead (T.lBook i).send (B.bypass t i).rx 5
  | Z => exact measurable_mapRead T.zBook.send B.Z 3
  | branch => exact measurable_mapRead T.branchBook.send (B.branchLink.rx) 1

def pipeline : Pipeline (Node k (Fin k)) (Packet L branch) n where
  delay := packetOffset
  source := T.src.send
  peak_source := T.src.peak
  relay := relay T B h
  peak_relay := by intro v y; cases v <;> simp only [relay, sendX, sendU] <;> apply Parity.Tx.peak
  measurable_relay := measurable_relay T B h
  past := by
    intro v x y hxy
    cases v <;> simp only [relay, packetOffset] at *
    all_goals simp (disch := decide) only [hxy]
  decode := T.sink.read
  measurable_decode := T.sink.meas

end PacketAssembly
end Networks.Exact
