import Networks.ExactBroadcastAPI

/-! Simultaneous decoding of the separated broadcast books. -/

noncomputable section
namespace Networks.Exact

open MeasureTheory Letters.Channel
open Parity (Rx coreRadius exists_digital_decoder)
open scoped Classical

namespace Broadcast

open Parity.Digital

variable {k n N branch : ℕ} {ζ R : ℝ} {g : ℚ}
variable {H : ScalarIC (Fin k)} {G : Gains k (Fin k)} {L : PacketLengths k}
variable (B : Book N n ζ) (C : BroadcastLabels L branch N)
variable (hn : 0 < n) (hg : DigitalGains H G g ζ R)

local instance : MeasurableSpace (Sym N) := ⊤
local instance : MeasurableSingletonClass (Sym N) := ⟨fun _ => trivial⟩

private theorem word_quiet {α : Type} (A : Label N α) (x : Option α) :
    B.word (x.elim none A.put) = quiet (tx B A) x := by
  cases x <;> simp [quiet, tx, B.silent]

include hn hg in
private theorem pair (t i : Fin k) :
    ∃ D : Rx (L.GateA i × L.GateB i) n, ∀ x y z, ‖z‖ ≤ R * Real.sqrt n →
      D.read ((G.AtoHL t i : ℝ) • (tx B (C.a i)).send x +
        (G.BtoHL t i : ℝ) • (tx B (C.b i)).send y + z) = (x, y) := by
  obtain ⟨D⟩ := many B hn (hg.localPair t i)
  let out := fun w : Bool → Sym N => ((C.a i).get (w true), (C.b i).get (w false))
  refine ⟨post D.rx out, fun x y z hz => ?_⟩
  let w := fun j : Bool => if j then (C.a i).put x else (C.b i).put y
  have he := D.ok w z hz
  simp only [total, Fintype.sum_bool, w, ite_true, Bool.false_eq_true, ite_false] at he
  simp only [post, out, tx, he true (Finset.mem_univ _), he false (Finset.mem_univ _),
    Bool.false_eq_true, ite_false, ite_true, (C.a i).ok, (C.b i).ok]

include hn hg in
private theorem allB :
    ∃ D : Rx (L.Common × (Fin k → (i : Fin k) → L.GateB i)) n,
    ∀ w b z, ‖z‖ ≤ R * Real.sqrt n →
      D.read (broadcastToX G ((tx B C.w).send w) (fun t i => (tx B (C.b i)).send (b t i)) + z) =
        (w, b) := by
  obtain ⟨D⟩ := many B hn (show Parity.DecodesFamily Finset.univ (xGains G) ζ R from hg.allB)
  let out := fun v : XIndex k → Sym N => (C.w.get (v none), fun t i => (C.b i).get (v (some (t, i))))
  refine ⟨post D.rx out, fun w b z hz => ?_⟩
  let v : XIndex k → Sym N := fun j => j.elim (C.w.put w) fun u => (C.b u.2).put (b u.1 u.2)
  have he : broadcastToX G ((tx B C.w).send w) (fun t i => (tx B (C.b i)).send (b t i)) =
      total B Finset.univ (xGains G) v := by
    apply Finset.sum_congr rfl
    intro j _
    cases j <;> rfl
  rw [he]
  have hv : D.rx.read (total B Finset.univ (xGains G) v + z) = v :=
    funext fun j => D.ok v z hz j (Finset.mem_univ _)
  refine (congrArg out hv).trans ?_
  simp only [out, v, Option.elim, C.w.ok, (C.b _).ok]

include hn hg in
private theorem commonJ (hG : G.PositiveDyadic) :
    ∃ (D : Rx L.Common n) (P : Rx (Space n) n),
      (∀ w x z, ‖x‖ ^ 2 ≤ (n : ℝ) → ‖z‖ ≤ R * Real.sqrt n →
        D.read ((G.l : ℝ) • x + (G.WtoJ : ℝ) • (tx B C.w).send w + z) = w) ∧
      (∀ w x z, ‖x‖ ^ 2 ≤ (n : ℝ) → ‖z‖ ≤ R * Real.sqrt n →
        P.read ((G.l : ℝ) • x + (G.WtoJ : ℝ) • quiet (tx B C.w) w + z) = (G.l : ℝ) • x + z) := by
  obtain ⟨d, hd, he⟩ := exists_digital_decoder B.word (G.WtoJ : ℝ) _
    ((|(G.l : ℝ)| + R) * Real.sqrt n) (by exact_mod_cast hG.WtoJ.1.le) B.sep (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hg.commonJ (by positivity))
  have read_ok (w : Option L.Common) (x z : Space n) (hx : ‖x‖ ^ 2 ≤ (n : ℝ))
      (hz : ‖z‖ ≤ R * Real.sqrt n) :
      d ((G.l : ℝ) • x + (G.WtoJ : ℝ) • quiet (tx B C.w) w + z) = w.elim none C.w.put := by
    rw [add_comm ((G.l : ℝ) • x), add_assoc, ← word_quiet B C.w w]
    apply he
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hz)
    rw [norm_smul, Real.norm_eq_abs]
    have hnorm : ‖x‖ ≤ Real.sqrt n := by
      simpa only [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hx
    exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  let D : Rx (Sym N) n := ⟨d, hd⟩
  let P : Rx (Space n) n :=
    ⟨fun y => y - (G.WtoJ : ℝ) • B.word (d y),
      measurable_id.sub (((measurable_of_finite B.word).comp hd).const_smul (G.WtoJ : ℝ))⟩
  refine ⟨post D C.w.get, P, ?_, ?_⟩
  · intro w x z hx hz
    exact (congrArg C.w.get (read_ok (some w) x z hx hz)).trans (C.w.ok w)
  · intro w x z hx hz
    dsimp only [P]
    rw [read_ok w x z hx hz, word_quiet]
    abel

include hn hg in
private theorem column (t i : Fin k) :
    ∃ (D : Rx (L.Common × (({s : Fin k // s ≠ t} → L.GateB i) × PayloadBits L.privateLen)) n)
      (P : Rx (Space n) n),
      (∀ w p (b : Fin k → Option (L.GateB i)) z, ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
        let x := D.read (broadcastToU G t i (quiet (tx B C.w) w) (quiet (tx B C.j) p)
          (fun s => quiet (tx B (C.b i)) (b s)) + z)
        (∀ a, w = some a → x.1 = a) ∧
        (∀ s : {s : Fin k // s ≠ t}, ∀ c, b s.val = some c → x.2.1 s = c) ∧
        (∀ a, p = some a → x.2.2 = a)) ∧
      (∀ w p (b : Fin k → Option (L.GateB i)) z, ‖z‖ ≤ coreRadius H i R * Real.sqrt n →
        P.read (broadcastToU G t i (quiet (tx B C.w) w) (quiet (tx B C.j) p)
          (fun s => quiet (tx B (C.b i)) (b s)) + z) = z) := by
  let S := (Finset.univ : Finset (UIndex k)).erase (some (some t))
  obtain ⟨D⟩ := many B hn (show Parity.DecodesFamily S (uGains G t i) ζ (coreRadius H i R) from
    hg.column t i)
  let out := fun v : UIndex k → Sym N =>
    (C.w.get (v none), (fun s : {s : Fin k // s ≠ t} => (C.b i).get (v (some (some s.val))),
      C.j.get (v (some none))))
  let codes := fun (w : Option L.Common) (p : Option (PayloadBits L.privateLen))
      (b : Fin k → Option (L.GateB i)) (a : UIndex k) =>
    a.elim (w.elim none C.w.put) fun y => y.elim (p.elim none C.j.put)
      fun s => (b s).elim none (C.b i).put
  have he w p (b : Fin k → Option (L.GateB i)) : broadcastToU G t i (quiet (tx B C.w) w) (quiet (tx B C.j) p)
      (fun s => quiet (tx B (C.b i)) (b s)) = total B S (uGains G t i) (codes w p b) := by
    apply Finset.sum_congr rfl
    intro a _
    rcases a with _ | (_ | s)
    · exact congrArg ((uGains G t i none : ℝ) • ·) (word_quiet B C.w w).symm
    · exact congrArg ((uGains G t i (some none) : ℝ) • ·) (word_quiet B C.j p).symm
    · exact congrArg ((uGains G t i (some (some s)) : ℝ) • ·) (word_quiet B (C.b i) (b s)).symm
  refine ⟨post D.rx out, D.remove, ?_, ?_⟩
  · intro w p b z hz
    dsimp only
    rw [he]
    let v := codes w p b
    have hw := D.ok v z hz none (by simp [S])
    have hp := D.ok v z hz (some none) (by simp [S])
    have hb (s : {s : Fin k // s ≠ t}) :=
      D.ok v z hz (some (some s.val)) (by simp [S, s.property])
    refine ⟨fun a ha => ?_, fun s c hc => ?_, fun a ha => ?_⟩
    · exact (congrArg C.w.get hw).trans (by simp only [v, codes, Option.elim, ha, C.w.ok])
    · exact (congrArg (C.b i).get (hb s)).trans (by simp only [v, codes, Option.elim, hc, (C.b i).ok])
    · exact (congrArg C.j.get hp).trans (by simp only [v, codes, Option.elim, ha, C.j.ok])
  · intro w p b z hz
    rw [he]
    exact D.remove_ok _ z hz

include hn hg in
private theorem destination (hg0 : g ≠ 0) (hpar : L.privateLen ≤ L.parityLen) :
    ∃ D : Rx (L.Message k × PayloadBits branch) n,
    ∀ x (h : L.privateLen ≤ L.parityLen) z, ‖z‖ ≤ R * Real.sqrt n →
      D.read (broadcastToSink G
        (fun t i => (tx B (C.d i)).send ((x.1.1 t i).1.1, (x.1.1 t i).2.1))
        (fun t i => (tx B (C.l i)).send ((x.1.1 t i).1.2, (x.1.1 t i).2.2))
        ((tx B C.z).send (L.privateIndex h (L.parityIndex (L.extras x.1.1)) x.1.2.1, x.1.2.2))
        ((tx B C.branch).send x.2) + z) = x := by
  have hD : Parity.DecodesFamily Finset.univ (sinkGains G) ζ R := by
    have hs : (if g = 0 then (Finset.univ : Finset (SinkIndex k)).erase none else Finset.univ) =
        Finset.univ := ite_eq_right hg0
    rw [← hs]
    exact @hg.sink
  obtain ⟨D⟩ := many B hn hD
  let out (v : SinkIndex k → Sym N) : L.Message k × PayloadBits branch :=
    let cells : Fin k → (i : Fin k) → L.Cell i := fun t i =>
      let d := (C.d i).get (v (some (some (true, t, i))))
      let l := (C.l i).get (v (some (some (false, t, i))))
      ((d.1, l.1), (d.2, l.2))
    let z := C.z.get (v (some none))
    ((cells, (L.decodeFresh hpar (L.parityIndex (L.extras cells)) z.1, z.2)), C.branch.get (v none))
  refine ⟨post D.rx out, ?_⟩
  intro x h z hz
  let d (t i : Fin k) : L.GateD i := ((x.1.1 t i).1.1, (x.1.1 t i).2.1)
  let l (t i : Fin k) : L.GateL i := ((x.1.1 t i).1.2, (x.1.1 t i).2.2)
  let q : L.GateZ := (L.privateIndex h (L.parityIndex (L.extras x.1.1)) x.1.2.1, x.1.2.2)
  let v : SinkIndex k → Sym N := fun j => j.elim (C.branch.put x.2) fun a =>
    a.elim (C.z.put q) fun w => if w.1 then (C.d w.2.2).put (d w.2.1 w.2.2)
      else (C.l w.2.2).put (l w.2.1 w.2.2)
  have he : broadcastToSink G (fun t i => (tx B (C.d i)).send (d t i))
      (fun t i => (tx B (C.l i)).send (l t i)) ((tx B C.z).send q) ((tx B C.branch).send x.2) =
      total B Finset.univ (sinkGains G) v := by
    apply Finset.sum_congr rfl
    intro j _
    rcases j with _ | (_ | ⟨p, t, i⟩)
    · rfl
    · rfl
    · cases p <;> rfl
  change (post D.rx out).read
    (broadcastToSink G (fun t i => (tx B (C.d i)).send (d t i))
      (fun t i => (tx B (C.l i)).send (l t i)) ((tx B C.z).send q) ((tx B C.branch).send x.2) + z) = x
  rw [he]
  have hv : D.rx.read (total B Finset.univ (sinkGains G) v + z) = v :=
    funext fun j => D.ok v z hz j (Finset.mem_univ _)
  refine (congrArg out hv).trans ?_
  have hc : (fun t (i : Fin k) => (((d t i).1, (l t i).1), (d t i).2, (l t i).2)) = x.1.1 := by
    funext t i
    simp only [d, l, Prod.mk.eta]
  simp only [out, v, Option.elim, ite_true, Bool.false_eq_true, ite_false, (C.d _).ok, (C.l _).ok,
    C.z.ok, C.branch.ok, hc, q, PacketLengths.decodeFresh_index, Prod.mk.eta]

end Broadcast

open Parity.Digital (single tx)

/-- The selected gains decode all the digital stages for a separated book. -/
theorem broadcast_books {k n N branch : ℕ} {ζ R : ℝ} {g : ℚ}
    {H : ScalarIC (Fin k)} {G : Gains k (Fin k)} {L : PacketLengths k}
    (B : Parity.Digital.Book N n ζ) (hn : 0 < n) (hg : DigitalGains H G g ζ R)
    (hG : G.PositiveDyadic) (hg0 : g ≠ 0) (hpar : L.privateLen ≤ L.parityLen)
    (C : BroadcastLabels L branch N) : Nonempty (BroadcastBooks H G n L branch R) := by
  obtain ⟨root, hr⟩ := single B hn C.src ⟨hG.source.1.le, hg.source⟩
  choose E he using fun t i => single B hn (C.a i) ⟨(hG.AtoE t i).1.le, hg.core t i⟩
  choose P hp using Broadcast.pair B C hn hg
  obtain ⟨X, hx⟩ := Broadcast.allB B C hn hg
  obtain ⟨Y, hy⟩ := single B hn C.w ⟨hG.WtoY.1.le, hg.commonY⟩
  obtain ⟨J, PJ, hj, hpj⟩ := Broadcast.commonJ B C hn hg hG
  choose U PU hu hpu using Broadcast.column B C hn hg
  obtain ⟨sink, hs⟩ := Broadcast.destination B C hn hg hg0 hpar
  exact ⟨⟨tx B C.src, fun i => tx B (C.a i), fun i => tx B (C.b i), tx B C.w, tx B C.j,
    fun i => tx B (C.d i), fun i => tx B (C.l i), tx B C.z, tx B C.branch, root, E, P, X, Y, J, PJ, U, PU,
    sink, hr, he, hp, hx, hy, hj, hpj, hu, hpu, hs⟩⟩

end Networks.Exact

#print axioms Networks.Exact.broadcast_books
