import Networks.PackingBase
import Mathlib.Computability.Halting

/-! Natural-number access to a family of question systems and the corresponding
disjoint-clique graphs. Only in-range queries must agree with the finite objects. -/

namespace Networks.Packing

/-- Label zero is the anchor clique. Other labels enumerate its copies. -/
def idx {L : ℕ} : Option (Fin L) → ℕ
  | none => 0
  | some t => t.val + 1

/-- A common algorithm for all questions, colors and forbidden answer pairs. -/
structure TestAccess {n : ℕ → ℕ} {m k : ℕ}
    (S : ∀ e, Test (Fin (n e)) (fun _ => Fin m) k) where
  count_comp : Computable n
  H : ℕ × ℕ × ℕ → Bool
  color : ℕ × ℕ × ℕ → ℕ
  forbidden : ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  H_comp : Computable H
  color_comp : Computable color
  forbidden_comp : Computable forbidden
  H_iff : ∀ e (x y : Fin (n e)), H (e,x,y) = true ↔ (x,y) ∈ (S e).H
  color_eq : ∀ e (x : Fin (n e)) (a : Fin m), color (e,x,a) = ((S e).color x a).val
  forbidden_iff : ∀ e (x y : Fin (n e)) (a b : Fin m),
    forbidden (e,x,y,a,b) = true ↔ (a,b) ∈ (S e).forbidden x y

/-- Adjacency queries take the instance and two triples of natural numbers.
Each triple gives a question, a clique label and a slot in the clique. -/
structure GraphAccess {n : ℕ → ℕ} {k : ℕ}
    (E : ∀ e, Finset (((Fin (n e) × Option (Fin (k+1))) × Fin (k+1)) ×
      ((Fin (n e) × Option (Fin (k+1))) × Fin (k+1)))) where
  count_comp : Computable n
  adj : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool
  adj_comp : Computable adj
  adj_iff : ∀ e (x : Fin (n e)) (i : Option (Fin (k+1))) (a : Fin (k+1))
      (y : Fin (n e)) (j : Option (Fin (k+1))) (b : Fin (k+1)),
    adj (e,x,idx i,a,y,idx j,b) = true ↔ (((x,i),a),((y,j),b)) ∈ E e

end Networks.Packing
