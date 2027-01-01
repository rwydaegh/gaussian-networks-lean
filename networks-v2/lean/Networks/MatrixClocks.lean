import Networks.MatrixTheorem
import Networks.MatrixGeneralUpper
import Networks.MatrixGeneralLower
import Networks.MatrixAux

/-! The two real matrix lemmas with polynomial rows for all auxiliary
domains. Traces and squared Frobenius errors are in ambient trace units. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixClock MatrixGlobal MatrixAux MatrixProgram MatrixPrinted MatrixLowerClock
open scoped Matrix Matrix.Norms.Frobenius Classical
variable {d n k : ℕ} {V J : Type} (S : MatrixBody.System d V J)

def Domain (X : V → Dove.Mat n) : Prop :=
  (∀ i, Contraction (X i)) ∧ ∀ j, Capacity.Edge.IsProjection (X (S.reward j))

theorem domain_relaxed (X : V → Dove.Mat n) :
    (relaxed S).Valid X ↔ Domain (relaxed S) X := by
  constructor
  · intro hx
    refine ⟨fun i => kind_contraction (hx i),fun j => ?_⟩
    have hh := hx ((relaxed S).reward j)
    rw [(relaxed S).reward_proj] at hh
    exact hh
  · rintro ⟨hc,hr⟩ v
    change (if v ∈ Set.range S.reward then Dove.Kind.proj else Dove.Kind.contr).Valid (X v)
    split
    · next hv =>
        obtain ⟨j,rfl⟩ := hv
        exact hr j
    · exact (contraction_iff_psd _).mp (hc v)

theorem rank_body {K : Set (Fin d → ℝ)}
    (hd : 0 < d) (hK : MatrixAdmission.Enumerated K) :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (S : MatrixBody.System d V J),
      (∀ n (X : V → Dove.Mat n), S.Valid X ↔ Domain S X) ∧ S.Realizes K := by
  obtain ⟨V,J,hV,hJ,T,hT⟩ := body hd hK
  exact ⟨V,J ⊕ V × Bool,hV,inferInstance,relaxed T,fun _ => domain_relaxed T,
    relaxed_realizes T hT⟩

theorem clocks {W : List Bool → Prop} (d : ℕ) (hk : 0 < k) (hW : REPred W) :
    ∃ (s : Seeds d k) (a : ℕ → ℝ) (V J : Type) (_ : Fintype V) (_ : Fintype J)
      (S : MatrixBody.System d V J), Uniform W s a ∧
      (∀ n (X : V → Dove.Mat n), S.Valid X ↔ Domain S X) ∧
      (∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ n (X : V → Dove.Mat n), S.Valid X →
        Nonempty (ClockExtraction s (fun j => X (S.reward j))
          (D * Real.sqrt (S.defect X)) C)) ∧
      ∀ x : Fin d → ℕ → Bool, Admitted W k x →
        S.Approaches (fun j => streamValue (x j)) := by
  obtain ⟨P,a,hu⟩ := uniform_plan d k hW
  obtain ⟨Q,κ,hQ,hκ,p,L,⟨hp⟩⟩ := printable_runs (MatrixCompile.printable d k P)
  obtain ⟨C,hC,h⟩ := clockUpper_of_prints hp.toPrints hu.size
  let T := ambient p L
  let V := MatrixRank.Var d k Q (Symbol d k) κ
  let J := MatrixRank.Row d k Q (Symbol d k) κ
  refine ⟨_,a,V,J ⊕ V × Bool,inferInstance,inferInstance,relaxed T,hu,
    fun _ => domain_relaxed T,⟨C,Real.sqrt (loss T),hC,Real.sqrt_nonneg _,?_⟩,
    fun x hx => relaxed_approaches T (clock_lower hk hp hu x hx)⟩
  intro n X hx
  obtain ⟨Y,hy,hr,hd⟩ := correct T hx
  obtain ⟨e⟩ := h n Y hy
  have he : delta p L Y ≤ Real.sqrt (loss T) * Real.sqrt ((relaxed T).defect X) := by
    rw [← Real.sqrt_mul (loss_nonneg T)]
    exact Real.sqrt_le_sqrt hd
  have heq : (fun j => X ((relaxed T).reward j)) = fun j => Y (.reward j) :=
    funext fun j => (hr j).symm
  rw [heq]
  exact e.mono hC (delta_nonneg p L Y) he

end Networks.MatrixSample
#print axioms Networks.MatrixSample.rank_body
#print axioms Networks.MatrixSample.clocks
