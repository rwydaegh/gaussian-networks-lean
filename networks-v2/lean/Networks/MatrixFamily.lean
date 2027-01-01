import Networks.MatrixStable
import Networks.MatrixLimit
import Networks.MatrixConvex

/-! Composition at the vector rank-body interface. The admissible language
uses one canonical stream for each rational point, including endpoints. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixCompile MatrixPrinted MatrixTruncate MatrixBound MatrixAdmission
open scoped Matrix
variable {d k : ℕ} {Q κ : Type}

theorem poly_compose {f : ℕ → ℝ} {a : ℕ → ℕ}
    (hf : Poly f) (ha : Poly (fun n => (a n : ℝ))) : Poly (fun n => f (a n)) := by
  obtain ⟨hn,C,hC,p,hp⟩ := hf
  exact ((Poly.const C hC).mul ((ha.add (Poly.const 1 zero_le_one)).pow p)).mono
    (fun n => hn (a n)) (fun n => hp _)

theorem input_poly (d k : ℕ) : Poly (fun n : ℕ => ((d*(k*(n+1)) : ℕ) : ℝ)) := by
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (Poly.const _ (by positivity)).mul
    ((Poly.const _ (by positivity)).mul (Poly.natCast.add (Poly.const 1 zero_le_one)))

def specialize (d k : ℕ) (s : ∀ m, MatrixSeed.ListOfRows m) : Seeds d k :=
  fun n => s (d*(k*(n+1)))

theorem specialize_seed (g : Names d) (s : ∀ m, MatrixSeed.ListOfRows m) (C : ℕ → ℝ)
    (hs : Poly (fun m => ((s m).size : ℝ))) (hC : Poly C)
    (hseed : ∀ m x, (Language g (List.ofFn x) → (s m).Perfect x) ∧
      (¬Language g (List.ofFn x) → (s m).Gap x (C m))) (k : ℕ) :
    Complete g (specialize d k s) ∧
      Gaps g (specialize d k s) (fun n => C (d*(k*(n+1)))) :=
  ⟨fun _ x => (hseed _ x).1,
    poly_compose (f := fun m => ((s m).size : ℝ)) (a := fun n => d*(k*(n+1))) hs (input_poly d k), poly_compose hC (input_poly d k), fun _ x => (hseed _ x).2⟩

def hull (g : Names d) : Set (Fin d → ℝ) :=
  closure (convexHull ℝ (Set.range fun i j => ((g i j).val : ℝ)))

theorem in_hull (g : Names d) (i : ℕ) : (fun j => ((g i j).val : ℝ)) ∈ hull g :=
  subset_closure (subset_convexHull ℝ _ (Set.mem_range_self i))

/-- The support theorem already applies to the actual compiled machine. -/
theorem stable_of_printer [Fintype κ] [DecidableEq κ] (c : Command κ (Symbol d k))
    (input : κ) {g : Names d} {s : Seeds d k} {C : ℕ → ℝ}
    (hd : 0 < d) (hk : 2 * (256 : ℝ)^2 < base k)
    (hc : ∀ i j, (g i j).val ∈ Set.Icc (0:ℚ) 1)
    (hg : Gaps g s C) (hp : Printer c input s) :
    ∃ L, ∃ _ : Runs ((c.compile input).fixed L) L s,
      (ambient ((c.compile input).fixed L) L).Stable (hull g) := by
  obtain ⟨L, ⟨r⟩⟩ := runs_of_printer c input s hp
  exact ⟨L,r,stable _ L hd hk hc hg r.toPrints (in_hull g)⟩

theorem realizes_of_runs [Fintype Q] [Fintype κ] (p : Fixed Q (Symbol d k) κ)
    (L : ℕ) {g : Names d} {s : Seeds d k} {C : ℕ → ℝ}
    (hd : 0 < d) (hk : 2 * (256 : ℝ)^2 < base k)
    (hc : ∀ i j, (g i j).val ∈ Set.Icc (0:ℚ) 1)
    (hg : Gaps g s C) (hp : Runs p L s)
    (hw : ∃ A : ℝ, 0 ≤ A ∧ ∀ i, FiniteWitnesses (ambient p L) k
      (fun j => MatrixAdmission.bits (g i j)) A) :
    (ambient p L).Realizes (hull g) := by
  have hk' : 0 < k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    subst k
    norm_num [base] at hk
  obtain ⟨A,hA,hW⟩ := hw
  refine ⟨stable _ L hd hk hc hg hp.toPrints (in_hull g), ?_⟩
  apply MatrixBody.System.approaches_closure_convexHull
  rintro _ ⟨i,rfl⟩
  exact approaches_point _ g hc hk' A hA hW i

theorem width_ok : 2 * (256 : ℝ)^2 < base 18 := by norm_num [base]

end Networks.MatrixSample
#print axioms Networks.MatrixSample.stable_of_printer
#print axioms Networks.MatrixSample.realizes_of_runs
