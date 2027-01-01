import Networks.DoveCatalog

/-! Exact simultaneous measurements supply the finite comparisons of the catalog. -/

namespace Networks.Dove.Family

open Contexts

noncomputable section

variable {V I : Type} [Fintype V] {n : I → ℕ}
variable (F : Family V I n) (N : ℕ) (r : V)

/-- Admit a question specified by uniform bit readings and retain its outcome labels. -/
theorem admit_labelled_bits {Ω B : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (coord : B → V) (bit : Ω → B → Bool)
    (hj : ∀ i, ∃ J : Joint Ω (n i), ∀ b, Reads J (F.X i (coord b)) (fun o => bit o b)) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord,
      ∃ e : Ω ≃ ↥((F.catalog N r).fibre W.question), ∀ o, W.bit (e o) = bit o := by
  let bad (v : V) (b : Bool) (o : Ω) : Prop :=
    ∃ j, v = coord j ∧ b = !(bit o j)
  have readBad (i : I) :
      ∃ J : Joint Ω (n i), ∀ v b o, bad v b o →
        F.X i v * J.Y o = if b then 0 else J.Y o := by
    obtain ⟨J, hJ⟩ := hj i
    refine ⟨J, ?_⟩
    intro v b o hb
    obtain ⟨j, rfl, rfl⟩ := hb
    cases hb : bit o j <;> simpa [hb] using hJ j o
  obtain ⟨c, e, hc⟩ := F.admit_question N r h bad readBad
  let W : BooleanWiring (D := F.catalog N r) coord := {
    question := c
    bit o := bit (e.symm o)
    opposite o j := by
      have hz := hc (coord j) (!(bit (e.symm o) j)) (e.symm o) ⟨j, rfl, rfl⟩
      simpa only [e.apply_symm_apply] using hz }
  refine ⟨W, e, fun o => ?_⟩
  change bit (e.symm (e o)) = bit o
  rw [e.symm_apply_apply]

/-- Every admitted outcome has the bit pattern of one of the proposed outcomes. -/
theorem admit_bits {Ω B : Type} [Fintype Ω] (h : Fintype.card Ω ≤ N)
    (coord : B → V) (bit : Ω → B → Bool)
    (hj : ∀ i, ∃ J : Joint Ω (n i), ∀ b, Reads J (F.X i (coord b)) (fun o => bit o b)) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord, ∀ o, ∃ a : Ω, W.bit o = bit a := by
  obtain ⟨W, e, he⟩ := F.admit_labelled_bits N r h coord bit hj
  refine ⟨W, fun o => ⟨e.symm o, ?_⟩⟩
  simpa only [e.apply_symm_apply] using he (e.symm o)

/-- A named constant projection is fixed by a one-outcome catalog question. -/
theorem forces (hN : 1 ≤ N) (v : V) (b : Bool)
    (hb : ∀ i, F.X i v = if b then 1 else 0) :
    (F.catalog N r).Forces v b := by
  have hcard : Fintype.card Unit ≤ N := by simpa using hN
  obtain ⟨W, hw⟩ := F.admit_bits N r hcard (fun _ : Unit => v) (fun _ _ => b) (by
    intro i
    let J : Joint Unit (n i) := {
      Y _ := 1
      proj _ := ⟨star_one _, mul_one _⟩
      sum := by simp
      orth := fun a c h => (h (Subsingleton.elim a c)).elim }
    refine ⟨J, ?_⟩
    intro _ _
    simpa [J] using hb i)
  refine ⟨W.question, ?_⟩
  intro o ho
  let a : ↥((F.catalog N r).fibre W.question) := ⟨o, ho⟩
  obtain ⟨_, hbit⟩ := hw a
  simpa only [congrFun hbit (), a] using W.opposite a ()

end
end Networks.Dove.Family
