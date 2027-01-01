import Mathlib.Computability.RE

/-! Computable bounded search over pairs of natural numbers. -/

namespace Capacity.EffectivePlanes

/-- Select the first coordinate of a pair satisfying a computable predicate within
the given bounds, whenever such a pair exists. -/
theorem find_two {α : Type} [Primcodable α] (b : α → ℕ) (f : α × ℕ × ℕ → Prop)
    (hb : Computable b) (hf : ComputablePred f) :
    ∃ t : α → ℕ, Computable t ∧
      ∀ x, (∃ i < b x, ∃ j < b x, f (x, i, j)) →
        t x < b x ∧ ∃ j < b x, f (x, t x, j) := by
  obtain ⟨test, htest, htest_spec⟩ := ComputablePred.computable_iff.mp hf
  have htest_iff (p : α × ℕ × ℕ) : f p ↔ test p = true :=
    Iff.of_eq (congrFun htest_spec p)
  let stop (x : α) := Nat.pair (b x) (b x)
  let accept (x : α) (n : ℕ) : Bool :=
    decide (n = stop x) ||
      (decide ((Nat.unpair n).1 < b x) &&
        (decide ((Nat.unpair n).2 < b x) && test (x, Nat.unpair n)))
  have hstop : Computable stop := Primrec₂.natPair.to_comp.comp hb hb
  have hbound : Computable (fun p : α × ℕ => b p.1) := hb.comp Computable.fst
  have hpair : Computable (fun p : α × ℕ => Nat.unpair p.2) :=
    Computable.unpair.comp Computable.snd
  have haccept : Computable₂ accept := by
    exact Primrec.or.to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.snd (hstop.comp Computable.fst))
      (Primrec.and.to_comp.comp
        (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp hpair) hbound)
        (Primrec.and.to_comp.comp
          (Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp hpair) hbound)
          (htest.comp (Computable.fst.pair hpair))))
  have htotal (x : α) : ∃ n, n ∈ Nat.rfind (accept x) := by
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := accept x) (m := stop x) (by simp [accept])
    exact ⟨n, hn⟩
  choose n hn using htotal
  have hcomp : Computable n := (Partrec.rfind haccept.partrec₂).of_eq_tot hn
  refine ⟨fun x => (Nat.unpair (n x)).1, Computable.fst.comp (Computable.unpair.comp hcomp), ?_⟩
  intro x hx
  obtain ⟨i, hi, j, hj, hij⟩ := hx
  have hbefore : Nat.pair i j < stop x :=
    (Nat.pair_lt_pair_left j hi).trans (Nat.pair_lt_pair_right (b x) hj)
  have hwitness : accept x (Nat.pair i j) = true := by
    simpa [accept, Nat.unpair_pair, hi, hj, hbefore.ne, ← htest_iff] using hij
  obtain ⟨m, hm, hmin⟩ := Nat.rfind_min' hwitness
  have hlt : n x < stop x := by
    rw [Part.mem_unique (hn x) hm]
    exact hmin.trans_lt hbefore
  have hn_spec := Part.mem_some_iff.mp (Nat.rfind_spec (hn x))
  have hs : accept x (n x) = true := hn_spec.symm
  simp only [accept, hlt.ne, decide_false, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, ← htest_iff] at hs
  exact ⟨hs.1, (Nat.unpair (n x)).2, hs.2⟩

end Capacity.EffectivePlanes
