import Networks.EnumSearchUnits

/-!
The strict lower cut of the limit has one semidecision procedure with
the network description and the requested rational as inputs.
-/

namespace Networks.Enum

open Capacity
open scoped Computability

variable {γ : Type*} {f : γ × ℕ → QCode}

def belowStream (f : γ × ℕ → QCode) (u : γ × QCode) : Prop :=
  ∃ j, u.2.val < (f (u.1,j)).val

theorem belowStream_re [Primcodable γ] (hf : Computable f) : REPred (belowStream f) := by
  let test (u : γ × QCode) (j : ℕ) := decide (u.2.val < (f (u.1,j)).val)
  have hc : Computable₂ test :=
    QCode.lt_comp.comp (Computable.snd.comp Computable.fst)
      (hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  have hs : Partrec (fun u => Nat.rfind fun j => Part.some (test u j)) :=
    Partrec.rfind hc.partrec.to₂
  refine hs.dom_re.of_eq fun u => Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨j,hj,_⟩
    exact ⟨j,by simpa [test,eq_comm] using hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by simp [test,hj],fun _ => trivial⟩

theorem StreamAt.belowStream_iff {p : γ} {x : ℝ} (hs : StreamAt f p x) (q : QCode) :
    belowStream f (p,q) ↔ (q.val : ℝ) < x := by
  rw [lt_isLUB_iff hs.2]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,Set.mem_range_self j,Rat.cast_lt.mpr hj⟩
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨j,Rat.cast_lt.mp hj⟩

end Networks.Enum
