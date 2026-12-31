import Capacity.LINSerialize
import Capacity.LINSchedule

/-! Primitive-recursive schedule lookups yield computable serialized games. -/

namespace Capacity.LIN

/-- Decode a test into its tape, position on that tape, and dummy-test flag. -/
private def coordinates (j : ℕ) : ℕ × ℕ × Bool :=
  (j / 2 / 4, j / 2 % 4, j % 2 == 1)

private theorem coordinates_prim : Primrec coordinates := by
  have half : Primrec (fun j : ℕ => j / 2) :=
    Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  exact (Primrec.nat_div.comp half (Primrec.const 4)).pair
    ((Primrec.nat_mod.comp half (Primrec.const 4)).pair
      (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)))

private theorem coordinates_eq (S : Schedule) (t : Fin S.game.tests) :
    coordinates t.val =
      ((S.index.symm t).1.1.val, (S.index.symm t).1.2.val, (S.index.symm t).2) := rfl

/-- A schedule with primitive-recursive access to its size and sampled entries
has a computable game encoding, including its always-accepting tests. -/
theorem encode_schedule {X : Type} [Primcodable X]
    (F : X → Schedule) (hn : Primrec fun x => (F x).n)
    (row : X × ℕ → ℕ) (col : X × ℕ × ℕ → ℕ) (pass : X × ℕ × ℕ × ℕ × ℕ → Bool)
    (hr : Primrec row) (hc : Primrec col) (hp : Primrec pass)
    (er : ∀ x (t : Fin (F x).n), row (x,t.val) = ((F x).row t).val)
    (ec : ∀ x (t : Fin (F x).n) (i : Fin 4), col (x,t.val,i.val) = ((F x).col t i).val)
    (ep : ∀ x (t : Fin (F x).n) (i : Fin 4) (a b : Fin 16),
      pass (x,t.val,i.val,a.val,b.val) = (F x).pass t i a b) :
    Computable fun x => (F x).game.encode := by
  let question (p : X × ℕ × Bool) : ℕ :=
    let u := coordinates p.2.1
    let n := (F p.1).n
    bif p.2.2 then
      n + (bif u.2.2 then u.1 + n * u.2.1 else col (p.1, u.1, u.2.1))
    else bif u.2.2 then u.1 else row (p.1, u.1)
  let losing (p : X × ℕ × ℕ × ℕ) : Bool :=
    let u := coordinates p.2.1
    bif u.2.2 then false else !pass (p.1, u.1, u.2.1, p.2.2.1, p.2.2.2)
  have sizeQuestions : Primrec (fun x => (F x).n + 4 * (F x).n) :=
    Primrec.nat_add.comp hn (Primrec.nat_mul.comp (Primrec.const 4) hn)
  have sizeTests : Primrec (fun x => (F x).n * 4 * 2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp hn (Primrec.const 4)) (Primrec.const 2)
  apply encode_of_access (fun x => (F x).game) sizeQuestions.to_comp sizeTests.to_comp
    question losing
  · apply Primrec.to_comp
    have hu : Primrec (fun p : X × ℕ × Bool => coordinates p.2.1) :=
      coordinates_prim.comp (Primrec.fst.comp Primrec.snd)
    have ht := Primrec.fst.comp hu
    have hi := Primrec.fst.comp (Primrec.snd.comp hu)
    have hd := Primrec.snd.comp (Primrec.snd.comp hu)
    have hsize := hn.comp (Primrec.fst : Primrec (@Prod.fst X (ℕ × Bool)))
    exact (Primrec.snd.comp Primrec.snd).cond
      (Primrec.nat_add.comp hsize
        (hd.cond (Primrec.nat_add.comp ht (Primrec.nat_mul.comp hsize hi))
          (hc.comp (Primrec.fst.pair (ht.pair hi)))))
      (hd.cond ht (hr.comp (Primrec.fst.pair ht)))
  · apply Primrec.to_comp
    have hu : Primrec (fun p : X × ℕ × ℕ × ℕ => coordinates p.2.1) :=
      coordinates_prim.comp (Primrec.fst.comp Primrec.snd)
    have ht := Primrec.fst.comp hu
    have hi := Primrec.fst.comp (Primrec.snd.comp hu)
    have hab : Primrec (fun p : X × ℕ × ℕ × ℕ => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact (Primrec.snd.comp (Primrec.snd.comp hu)).cond (Primrec.const false)
      (Primrec.not.comp (hp.comp (Primrec.fst.pair (ht.pair (hi.pair hab)))))
  · intro x t b
    change question (x,t.val,b) = ((F x).occurrence ((F x).index.symm t) b).val
    dsimp only [question, Prod.fst, Prod.snd]
    rw [coordinates_eq]
    let u := (F x).index.symm t
    change (bif b then (F x).n +
      (bif u.2 then u.1.1.val + (F x).n * u.1.2.val else col (x,u.1.1.val,u.1.2.val))
      else bif u.2 then u.1.1.val else row (x,u.1.1.val)) = ((F x).occurrence u b).val
    cases b <;> cases h : u.2 <;>
      simp [h, Schedule.occurrence, Schedule.left, Schedule.right, er, ec]
  · intro x t a b
    change losing (x,t.val,a.val,b.val) = decide ((a,b) ∈ (F x).losses ((F x).index.symm t))
    dsimp only [losing, Prod.fst, Prod.snd]
    rw [coordinates_eq]
    let u := (F x).index.symm t
    change (bif u.2 then false else !pass (x,u.1.1.val,u.1.2.val,a.val,b.val)) =
      decide ((a,b) ∈ (F x).losses u)
    cases h : u.2 <;> simp [h, Schedule.losses, ep]

end Capacity.LIN
