import Capacity.LayoutSerialization

/-! Computable random access determines the serialized description of a finite game. -/

namespace Capacity.LIN

private theorem tabulate_comp {X Y : Type} [Primcodable X] [Primcodable Y]
    {n : X → ℕ} {f : X → ℕ → Y} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun x => List.ofFn fun i : Fin (n x) => f x i.val) := by
  have step : Computable₂ (fun x : X => fun s : ℕ × List Y => s.2 ++ [f x s.1]) :=
    Computable₂.mk (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const []) step).of_eq fun x => ?_
  induction n x with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun l : List Y => l ++ [f x k]) ih

/-- Game sizes and table lookups determine the computability of the serialized game.
The lookups need only be correct at valid indices. -/
theorem encode_of_access {X : Type} [Primcodable X] {A : ℕ}
    (F : X → FiniteGame A)
    (hq : Computable fun x => (F x).questions)
    (ht : Computable fun x => (F x).tests)
    (q : X × ℕ × Bool → ℕ) (l : X × ℕ × ℕ × ℕ → Bool)
    (hcq : Computable q) (hcl : Computable l)
    (heq : ∀ x (t : Fin (F x).tests) b, q (x,t.val,b) = ((F x).question (t,b)).val)
    (hel : ∀ x (t : Fin (F x).tests) (a b : Fin A),
      l (x,t.val,a.val,b.val) = decide ((a,b) ∈ (F x).losing t)) :
    Computable (fun x => (F x).encode) := by
  have questionSize := Primrec.nat_mul.to_comp.comp ht (Computable.const 2)
  have lossSize := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp ht (Computable.const A)) (Computable.const A)
  have questionAt : Computable₂ (fun x i => q (x, i / 2, i % 2 == 1)) :=
    (hcq.comp (Computable.fst.pair
      ((Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2)).pair
        (Primrec.beq.to_comp.comp (Primrec.nat_mod.to_comp.comp Computable.snd
          (Computable.const 2)) (Computable.const 1))))).to₂
  have divA : Computable (fun i : ℕ => i / A) :=
    Primrec.nat_div.to_comp.comp Computable.id (Computable.const A)
  have modA : Computable (fun i : ℕ => i % A) :=
    Primrec.nat_mod.to_comp.comp Computable.id (Computable.const A)
  have lossAt : Computable₂ (fun x i => l (x, i / A / A, i / A % A, i % A)) :=
    (hcl.comp (Computable.fst.pair
      ((divA.comp (divA.comp Computable.snd)).pair
        ((modA.comp (divA.comp Computable.snd)).pair (modA.comp Computable.snd))))).to₂
  refine (hq.pair (ht.pair ((tabulate_comp questionSize questionAt).pair
    (tabulate_comp lossSize lossAt)))).of_eq fun x => ?_
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    funext i
    exact heq x ((F x).occurrenceIndex.symm i).1 ((F x).occurrenceIndex.symm i).2
  · change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    funext i
    exact hel x i.divNat.divNat i.divNat.modNat i.modNat

end Capacity.LIN
