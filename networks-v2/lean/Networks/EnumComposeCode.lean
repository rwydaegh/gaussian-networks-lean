import Networks.EnumClip
import Networks.EnumNoiseBlocks
import Networks.EnumOuterBook
import Networks.RelayModel

/-!
Repeat a strictly causal inner code, inserting a silent symbol at the end
of each block. Each transmitter monitors its own cumulative energy.
-/

noncomputable section

namespace Networks.Enum

open Letters.Channel MeasureTheory

variable {ι : Type} {n B : ℕ} (c : RelayCode ι n) (C : OuterBook c.M B)

/-- An outer index is a word from the selected book. The relays reset on
each block. Their energy budgets span the whole transmission. -/
def compose : RelayCode ι (B * (n + 1)) where
  M := ↥C.words
  send a := clip (join (fun b => c.send (a.1 b)))
  relay i y := clip (join (fun b => c.relay i (part b y)))
  measurable_relay i := (clip_measurable _).comp (measurable_join.comp
    (Measurable.of_eval fun b => (c.measurable_relay i).comp (measurable_part b)))
  strict i t x y h := clip_congr t fun s hs =>
    join_strict (c.relay i) (c.strict i) s x y fun u hu => h u (hu.trans_le hs)
  decode y := C.decode (fun b => c.decode (part b y))
  measurable_decode := C.measurable_decode.comp
    (Measurable.of_eval fun b => c.measurable_decode.comp (measurable_part b))

theorem compose_peak : (compose c C).peak :=
  ⟨fun _ => clip_peak _, fun _ _ => clip_peak _⟩

theorem compose_rate : (compose c C).rate =
    Real.log (Fintype.card ↥C.words) / ((B : ℝ) * (n + 1)) := by
  change Real.log (Fintype.card ↥C.words) / ((B * (n + 1) : ℕ) : ℝ) = _
  push_cast
  rfl

variable (a : ↥C.words)
    (hs : (∑ b, ‖c.send (a.1 b)‖ ^ 2) ≤ ((n : ℝ) + 1) * B)

include hs in
theorem compose_send (b : Fin B) : part b ((compose c C).send a) = c.send (a.1 b) := by
  have h : ‖join (fun b => c.send (a.1 b))‖ ^ 2 ≤ ((B * (n + 1) : ℕ) : ℝ) := by
    rw [join_energy, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (B : ℝ)]
    exact hs
  change part b (clip (join (fun b => c.send (a.1 b)))) = _
  rw [clip_eq h, part_join]

variable [Fintype ι] (G : RelayChannel ι) (z : ι → Space (B * (n + 1)))
    (hr : ∀ i, (∑ b, ‖G.transmit c i (a.1 b, fun j => part b (z j))‖ ^ 2) ≤
      ((n : ℝ) + 1) * B)

include hs hr in
/-- If every nominal total fits, topological induction shows that all
transmitted blocks agree with the nominal blocks on the same noises. -/
theorem compose_transmit (i : ι) (b : Fin B) :
    part b (G.transmit (compose c C) i (a, z)) =
      G.transmit c i (a.1 b, fun j => part b (z j)) := by
  induction i using WellFounded.induction (measure (fun i => G.level i)).wf generalizing b with
  | h i ih =>
    have ho (u : Fin B) : part u (G.observed (compose c C) i (a, z)) =
        G.observed c i (a.1 u, fun j => part u (z j)) := by
      simp only [RelayChannel.observed, map_add, map_smul, map_sum, compose_send c C a hs]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : G.gain i j = 0
      · simp [hj]
      rw [ih j (G.acyclic _ _ hj) u]
    have he : (fun u => c.relay i (part u (G.observed (compose c C) i (a, z)))) =
        (fun u => G.transmit c i (a.1 u, fun j => part u (z j))) := by
      funext u
      rw [ho u, G.transmit_eq c]
    have hp : ‖join (fun u => G.transmit c i (a.1 u, fun j => part u (z j)))‖ ^ 2 ≤
        ((B * (n + 1) : ℕ) : ℝ) := by
      rw [join_energy, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm (B : ℝ)]
      exact hr i
    rw [G.transmit_eq (compose c C)]
    change part b (clip (join (fun u =>
      c.relay i (part u (G.observed (compose c C) i (a, z)))))) = _
    rw [he, clip_eq hp, part_join]

end Networks.Enum
