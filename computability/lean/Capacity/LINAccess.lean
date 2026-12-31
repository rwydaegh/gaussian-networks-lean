import Capacity.LINGame
import Capacity.LINLookup

/-! The integer test and answer labels recover exactly the bits used in
the game. This gives computable access to all entries of the serialized game. -/

namespace Capacity.LIN

open LinearTest Primrec

theorem sampler_encode {X : Type} [Primcodable X] {F : X → Canon.Sampler}
    (h : Canon.Effective F) :
    Computable fun x => (schedule (F x)).game.encode := by
  let r (z : X × ℕ) := ((F z.1).game.draw fun i => Flat.bits z.2 i.val).val
  let m (z : X × ℕ) := (F z.1).ar (r z)
  let j (z : X × ℕ × ℕ) := z.2.2 % m (z.1, z.2.1)
  let col (z : X × ℕ × ℕ) := (F z.1).columnID (r (z.1,z.2.1)) (j z)
  let pass (z : X × ℕ × ℕ × ℕ × ℕ) :=
    (Flat.bitParity z.2.2.2.1 (m (z.1,z.2.1)) == (F z.1).rhs (r (z.1,z.2.1))) &&
      (Flat.bits z.2.2.2.1 (j (z.1,z.2.1,z.2.2.1)) == Flat.bits z.2.2.2.2 0)
  have hr : Primrec r := h.read
  have hm : Primrec m := h.arities.comp (fst.pair hr)
  have pair₁ : Primrec (fun z : X × ℕ × ℕ => (z.1,z.2.1)) := fst.pair (fst.comp snd)
  have hj : Primrec j := nat_mod.comp (snd.comp snd) (hm.comp pair₁)
  have hc : Primrec col := h.columns.comp (fst.pair ((hr.comp pair₁).pair hj))
  have hp : Primrec pass := by
    have pair₂ : Primrec (fun z : X × ℕ × ℕ × ℕ × ℕ => (z.1,z.2.1)) := fst.pair (fst.comp snd)
    have tail₂ : Primrec (fun z : X × ℕ × ℕ × ℕ × ℕ => z.2.2) := snd.comp snd
    have ha := fst.comp (snd.comp tail₂)
    have hb := snd.comp (snd.comp tail₂)
    have hi := hj.comp (fst.pair ((fst.comp snd).pair (fst.comp tail₂)))
    exact Primrec.and.comp (Primrec.beq.comp (Flat.bitParity_pr.comp ha (hm.comp pair₂))
      (h.rhs.comp (fst.pair (hr.comp pair₂))))
      (Primrec.beq.comp (Flat.bits_pr.comp ha hi) (Flat.bits_pr.comp hb (const 0)))
  refine encode_schedule (fun x => schedule (F x)) (Flat.powTwo_pr.comp h.tape)
    r col pass hr hc hp (fun _ _ => rfl) (fun _ _ _ => rfl) ?_
  intro x t i a b
  change ((Flat.bitParity a.val ((F x).game.arity (row (F x) t)) ==
    (F x).game.rhs (row (F x) t)) &&
    (Flat.bits a.val (slot (F x) (row (F x) t) i).val == bit b)) = _
  unfold Flat.bitParity
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

end Capacity.LIN
