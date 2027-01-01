import Capacity.PlaneCoord
import Mathlib.Computability.Partrec

/-! Primitive recursive coordinates and generator actions for the encoded projective planes. -/

namespace Capacity.EffectivePlanes

open Capacity.Projective Capacity.SLGenerators

private theorem coord_prim : Primrec (fun x : ℕ × ℕ × ℕ => coord x.1 x.2.1 x.2.2) := by
  have p : Primrec (fun x : ℕ × ℕ × ℕ => x.1) := Primrec.fst
  have u : Primrec (fun x : ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have k : Primrec (fun x : ℕ × ℕ × ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
  have square := Primrec.nat_mul.comp p p
  have k0 := Primrec.eq.comp k (Primrec.const 0)
  have k1 := Primrec.eq.comp k (Primrec.const 1)
  unfold coord
  exact Primrec.ite (Primrec.nat_lt.comp u square)
    (Primrec.ite k0 (Primrec.nat_mod.comp u p)
      (Primrec.ite k1 (Primrec.nat_div.comp u p) (Primrec.const 1)))
    (Primrec.ite (Primrec.nat_lt.comp u (Primrec.nat_add.comp square p))
      (Primrec.ite k0 (Primrec.nat_sub.comp u square)
        (Primrec.ite k1 (Primrec.const 1) (Primrec.const 0)))
      (Primrec.ite k0 (Primrec.const 1) (Primrec.const 0)))

theorem coord_comp : Computable (fun x : ℕ × ℕ × ℕ => coord x.1 x.2.1 x.2.2) :=
  coord_prim.to_comp

private theorem label_project_prim {σ : Type} [Primcodable σ] (f : Label → σ) :
    Primrec (fun g : ℕ => f (label g)) := by
  let index (g : ℕ) : Fin 12 := ⟨g % 12, Nat.mod_lt _ (by decide)⟩
  have hi : Primrec index :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const 12))
  have table := Primrec.dom_finite (fun i : Fin 12 => f (label i.val))
  refine (table.comp hi).of_eq fun g => ?_
  change f (label (g % 12)) = f (label g)
  simp only [label, Nat.mod_mod]

theorem move_comp : Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
    move x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Input := ℕ × ℕ × ℕ × ℕ
  have p : Primrec (fun x : Input => x.1) := Primrec.fst
  have g : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp Primrec.snd
  have u : Primrec (fun x : Input => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have k : Primrec (fun x : Input => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have row := (label_project_prim (fun a => a.1.val.1.val)).comp g
  have col := (label_project_prim (fun a => a.1.val.2.val)).comp g
  have sign := (label_project_prim Prod.snd).comp g
  have coeff := Primrec.ite (Primrec.eq.comp sign (Primrec.const true))
    (Primrec.const (1 : ℕ)) (Primrec.nat_sub.comp p (Primrec.const 1))
  apply Primrec.to_comp
  unfold move
  exact Primrec.nat_add.comp (coord_prim.comp (p.pair (u.pair k)))
    (Primrec.ite (Primrec.eq.comp k row)
      (Primrec.nat_mul.comp coeff (coord_prim.comp (p.pair (u.pair col))))
      (Primrec.const 0))

end Capacity.EffectivePlanes
