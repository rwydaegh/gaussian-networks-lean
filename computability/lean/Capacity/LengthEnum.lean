import Capacity.LengthDefs

namespace Capacity.LengthGrid

private def entries (n d : ℕ) : List QCode :=
  let indices := List.range (n * (d + 1) + 1)
  indices.flatMap fun p => indices.map fun q => (p, q, d)

private theorem entries_prim : Primrec (fun a : ℕ × ℕ => entries a.1 a.2) := by
  have range_prim : Primrec (fun a : ℕ × ℕ => List.range (a.1 * (a.2 + 1) + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.const 1))
  have code_prim : Primrec₂ (fun (a : (ℕ × ℕ) × ℕ) (q : ℕ) => (a.2, q, a.1.2)) :=
    Primrec.to₂ <| (Primrec.snd.comp Primrec.fst).pair
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact Primrec.list_flatMap range_prim
    (Primrec.to₂ (Primrec.list_map (range_prim.comp Primrec.fst) code_prim))

private def words (alphabet : List QCode) (length : ℕ) : List (List QCode) :=
  length.rec [[]] fun _ tails => alphabet.flatMap fun a => tails.map (List.cons a)

private theorem words_prim : Primrec₂ words :=
  Primrec.nat_rec (Primrec.const [[]])
    (Primrec.to₂ <| Primrec.list_flatMap Primrec.fst <|
      Primrec.to₂ <| Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) <|
        Primrec.to₂ <| Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem mem_words {alphabet : List QCode} (u : List QCode)
    (hu : ∀ a ∈ u, a ∈ alphabet) : u ∈ words alphabet u.length := by
  induction u with
  | nil => simp [words]
  | cons a u ih =>
    change a :: u ∈ alphabet.flatMap (fun b => (words alphabet u.length).map (List.cons b))
    exact List.mem_flatMap.mpr ⟨a, hu a (by simp), List.mem_map.mpr
      ⟨u, ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)), rfl⟩⟩

/-- Enumerate row-major codes for every factor on the bounded rational mesh. -/
theorem enumerate_mesh : ∃ f : ℕ × ℕ → List (List QCode), Computable f ∧
    ∀ n d (X : Mat n), OnMesh d X → ∃ u ∈ f (n,d), factor n u = X := by
  refine ⟨fun a => words (entries a.1 a.2) (a.1 * a.1),
    (words_prim.comp entries_prim (Primrec.nat_mul.comp Primrec.fst Primrec.fst)).to_comp, ?_⟩
  intro n d X hX
  choose p q hp hq he using hX
  let cell : Fin n × Fin n → QCode := fun ij => (p ij.1 ij.2, q ij.1 ij.2, d)
  let u := List.ofFn (fun k : Fin (n * n) => cell (finProdFinEquiv.symm k))
  have hu : ∀ a ∈ u, a ∈ entries n d := by
    intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    let ij : Fin n × Fin n := finProdFinEquiv.symm k
    exact List.mem_flatMap.mpr ⟨p ij.1 ij.2, List.mem_range.mpr (Nat.lt_succ_of_le (hp _ _)),
      List.mem_map.mpr ⟨q ij.1 ij.2, List.mem_range.mpr (Nat.lt_succ_of_le (hq _ _)), rfl⟩⟩
  refine ⟨u, ?_, ?_⟩
  · simpa only [u, List.length_ofFn] using mem_words u hu
  · apply Matrix.ext
    intro i j
    let k : Fin (n * n) := finProdFinEquiv (i, j)
    have hk : k.val = i.val * n + j.val := by
      change j.val + n * i.val = _
      ac_rfl
    change (((u[i.val * n + j.val]?).getD (0,0,0)).val : ℝ) = X i j
    rw [← hk]
    simp only [u, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]
    change ((cell (finProdFinEquiv.symm (finProdFinEquiv (i, j)))).val : ℝ) = X i j
    rw [Equiv.symm_apply_apply]
    simp [cell, QCode.val, he i j]

end Capacity.LengthGrid
