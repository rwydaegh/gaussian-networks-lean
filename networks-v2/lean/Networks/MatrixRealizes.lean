import Networks.MatrixEffective
import Networks.MatrixCutoff
import Networks.MatrixTapePackedRecipe
import Networks.RangeGridEnum

/-! A finite rational system for an enumerated body, including the fixed
nine-coordinate grid. The only program input here is a uniform bounded
counter implementation of the explicitly specified seed printing task. -/

noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixPrinted MatrixAdmission MatrixTruncate
variable {d k L : ℕ} {Q κ : Type}

theorem finite_witnesses [Fintype Q] [Fintype κ] {p : Fixed Q (Symbol d k) κ}
    {g : Names d} {s : Seeds d k} (hk : 0 < k)
    (hp : Runs p L s) (hcomp : Complete g s) (i : ℕ) :
    FiniteWitnesses (ambient p L) k (fun j => MatrixAdmission.bits (g i j))
      (rowCount d k Q κ) :=
  finite_of_levels (x := fun j => MatrixAdmission.bits (g i j)) hk
    (fun _ n => Tape.exists_level hp hcomp i n.isLt)

/-- The upper bound and the finite witnesses share one concrete matrix system. -/
theorem realizes [Fintype Q] [Fintype κ] {p : Fixed Q (Symbol d k) κ}
    {g : Names d} {s : Seeds d k} {C : ℕ → ℝ}
    (hd : 0 < d) (hk : 2 * (256 : ℝ)^2 < base k)
    (hc : ∀ i j, (g i j).val ∈ Set.Icc (0:ℚ) 1) (hg : Gaps g s C)
    (hp : Runs p L s) (hcomp : Complete g s) :
    (ambient p L).Realizes (hull g) := by
  have hk' : 0 < k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst k
    norm_num [base] at hk
  exact realizes_of_runs p L hd hk hc hg hp
    ⟨rowCount d k Q κ, Nat.cast_nonneg _, finite_witnesses hk' hp hcomp⟩

theorem body_of_printable {K : Set (Fin d → ℝ)}
    (hd : 0 < d) (hK : Enumerated K) (hprint : ∀ S, Printable d 18 S) :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System d V J),
      S.Realizes K := by
  obtain ⟨g,hg,hc,rfl⟩ := hK
  obtain ⟨s,C,Q,κ,hQ,hκ,p,L,hcomp,hgap,⟨hp⟩⟩ := effective_runs hprint hg
  exact ⟨MatrixRank.Var d 18 Q (Symbol d 18) κ, MatrixRank.Row d 18 Q (Symbol d 18) κ,
    inferInstance, inferInstance, ambient p L, realizes hd width_ok hc hgap hp hcomp⟩

theorem grid_of_printable (hprint : ∀ S, Printable 9 18 S) :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System 9 V J),
      S.Realizes Range.programBody9 :=
  body_of_printable (by decide) Range.programBody9_enumerable hprint

end Networks.MatrixSample
#print axioms Networks.MatrixSample.finite_witnesses
#print axioms Networks.MatrixSample.realizes
#print axioms Networks.MatrixSample.body_of_printable
#print axioms Networks.MatrixSample.grid_of_printable
