import Advance.CanonAccess
import Capacity.LINSchedule

/-! The canonical sampler has either one or four positions per row.
The test index specifies a tape and one of four equally likely positions. -/

noncomputable section
namespace Capacity.LIN

open LinearTest

variable (S : Canon.Sampler)

def slot (r : Fin S.game.rows) (i : Fin 4) : Fin (S.game.arity r) :=
  ⟨i.val % S.game.arity r, Nat.mod_lt _ (S.game.positive r)⟩

def answer (r : Fin S.game.rows) (a : Fin 16) : Game.Answer S.game r :=
  fun i => Flat.bits a.val i.val

def bit (b : Fin 16) := Flat.bits b.val 0

def row (t : Fin (2 ^ S.tape)) : Fin S.game.rows :=
  S.game.draw ((Flat.bitsEquiv S.tape).symm t)

def schedule : Schedule where
  n := 2 ^ S.tape
  pos := Nat.pow_pos (by decide)
  row := row S
  col t i := S.game.port (row S t) (slot S (row S t) i)
  pass t i a b := Game.accepts (G := S.game) (row S t) (slot S (row S t) i)
    (answer S (row S t) a) (bit b)

end Capacity.LIN
