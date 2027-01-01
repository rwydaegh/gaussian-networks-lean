import Networks.MatrixEffective
import Networks.MatrixCutoff
import Networks.MatrixTapePackedRecipe

/-! The converse clock implication for arbitrary binary streams. No
enumerator or rationality hypothesis is imposed on the limiting point. -/
noncomputable section
namespace Networks.MatrixSample
open MatrixProgram MatrixPrinted MatrixLowerClock MatrixWord MatrixBound
variable {d k B n L : ℕ} {Q κ : Type}

def interleaved (x : Fin d → ℕ → Bool) (k n : ℕ) (u : Fin (d*(k*n))) : Bool :=
  let (l,r,j) := (indexEquiv d k n).symm u
  x j (k*l.val+r.val)

theorem interleaved_at (x : Fin d → ℕ → Bool) (l : Fin n) (r : Fin k) (j : Fin d) :
    interleaved x k n (index l r j) = x j (k*l.val+r.val) := by
  simp [interleaved, index]

theorem prefix_interleaved (x : Fin d → ℕ → Bool) (h : n+1 ≤ B) :
    Tape.prefixBits h (streamChunk x k B) = interleaved x k (n+1) := by
  funext u
  obtain ⟨l,r,j,rfl⟩ := index_surjective u
  rw [Tape.prefixBits_index, interleaved_at]
  rfl

def Admitted (W : List Bool → Prop) (k : ℕ) (x : Fin d → ℕ → Bool) : Prop :=
  ∀ n : ℕ, W (List.ofFn (interleaved x k (n+1)))

structure Uniform (W : List Bool → Prop) (s : Seeds d k) (C : ℕ → ℝ) : Prop where
  size : Poly (fun n => ((s n).size : ℝ))
  penalty : Poly C
  complete : ∀ n u, W (List.ofFn u) → (s n).Perfect u
  gap : ∀ n u, ¬ W (List.ofFn u) → (s n).Gap u (C n)

theorem uniform_plan {W : List Bool → Prop} (d k : ℕ) (hW : REPred W) :
    ∃ (S : Seed.Plan) (C : ℕ → ℝ), Uniform W (specialize d k S.tests) C := by
  obtain ⟨S,A,hA,hseed⟩ := Seed.effective hW
  let m := fun n => d*(k*(n+1))
  refine ⟨S,fun n => S.price A (m n),?_,?_,fun _ x => (hseed _ x).1,fun _ x => (hseed _ x).2⟩
  · exact poly_compose (f := fun l => ((S.tests l).size : ℝ)) (a := m)
      S.size_poly (input_poly d k)
  · exact poly_compose (f := S.price A) (a := m) (S.price_poly hA.le) (input_poly d k)

theorem clock_lower [Fintype Q] [Fintype κ] {p : Fixed Q (Symbol d k) κ}
    {W : List Bool → Prop} {s : Seeds d k} {C : ℕ → ℝ}
    (hk : 0 < k) (hp : Runs p L s) (h : Uniform W s C)
    (x : Fin d → ℕ → Bool) (hx : Admitted W k x) :
    (ambient p L).Approaches (fun j => streamValue (x j)) := by
  refine approaches_of_witnesses _ x (rowCount d k Q κ) (Nat.cast_nonneg _) hk ?_
  apply finite_of_levels hk
  intro N n
  apply Tape.exists_level_of_perfect hp (streamChunk x k (N+1)) n.isLt
  rw [prefix_interleaved]
  exact h.complete _ _ (hx _)

end Networks.MatrixSample
#print axioms Networks.MatrixSample.uniform_plan
#print axioms Networks.MatrixSample.clock_lower
