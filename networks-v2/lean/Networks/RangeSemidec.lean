import Networks.Degree

namespace Networks.Range

open Capacity
open scoped Computability

/-- A single algorithm gives rational upper bounds at every encoded rational input.
The bounds need only have the specified infimum. -/
def UniformUpperApprox (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ upper : (ℕ × ℕ × QCode) × ℕ → QCode, Computable upper ∧
    ∀ p : ℕ × ℕ × QCode,
      IsGLB (Set.range fun n => ((upper (p, n)).val : ℝ)) (f p.1 p.2.1 (p.2.2.val : ℝ))

/-- Search for a rational upper bound strictly below a rational lower bound. -/
theorem semidecidable_lt_of_leftCE {f : ℕ → ℕ → ℝ → ℝ} {A : ℝ}
    (hA : LeftCE A) (hf : UniformUpperApprox f) :
    REPred (fun p : ℕ × ℕ × QCode => f p.1 p.2.1 (p.2.2.val : ℝ) < A) := by
  obtain ⟨lower, hlower, _, hsup⟩ := hA
  obtain ⟨upper, hupper, hinf⟩ := hf
  let test (p : ℕ × ℕ × QCode) (n : ℕ) :=
    decide ((upper (p, n.unpair.1)).val < (lower n.unpair.2).val)
  have hstages : Computable (fun t : (ℕ × ℕ × QCode) × ℕ => t.2.unpair) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have htest : Computable₂ test :=
    QCode.lt_comp.comp (hupper.comp (Computable.fst.pair (Computable.fst.comp hstages)))
      (hlower.comp (Computable.snd.comp hstages))
  have hsearch : Partrec (fun p => Nat.rfind fun n => Part.some (test p n)) :=
    Partrec.rfind htest.partrec.to₂
  refine hsearch.dom_re.of_eq fun p => Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    have hlt : ((upper (p, n.unpair.1)).val : ℝ) < (lower n.unpair.2).val := by
      rw [Rat.cast_lt]
      simpa [test, eq_comm] using hn
    exact ((hinf p).1 (Set.mem_range_self n.unpair.1)).trans_lt
      (hlt.trans_le (hsup.1 (Set.mem_range_self n.unpair.2)))
  · intro h
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (lt_isLUB_iff hsup).mp h
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (isGLB_lt_iff (hinf p)).mp hm
    have hlt : (upper (p, n)).val < (lower m).val := (Rat.cast_lt (K := ℝ)).mp hn
    exact ⟨Nat.pair n m, by simp [test, hlt], fun _ => trivial⟩

end Networks.Range
