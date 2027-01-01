import Networks.DoveCatalogWireCore
import Networks.DoveBoolean
import Networks.DoveUnion

/-! Exact simultaneous measurements supply the finite comparisons of the catalog. -/

namespace Networks.Dove.Family

open Contexts

noncomputable section

variable {V I : Type} [Fintype V] {n : I → ℕ}
variable (F : Family V I n) (N : ℕ) (r : V)

private theorem card_pair_le {N : ℕ} (hN : 4 ≤ N) : Fintype.card (Bool × Bool) ≤ N := by
  have hcard : Fintype.card (Bool × Bool) = 4 := by decide
  rwa [hcard]

/-- Commuting named projections supply the four-outcome comparison question. -/
theorem pair_wire (hN : 4 ≤ N) (v w : V)
    (hc : ∀ i, Commute (F.X i v) (F.X i w)) :
    Nonempty (BooleanWiring (D := F.catalog N r) (pairCoords v w)) := by
  obtain ⟨W, _⟩ := F.admit_bits N r (card_pair_le hN) (pairCoords v w)
    (fun o b => if b then o.2 else o.1) (by
      intro i
      obtain ⟨J, hv, hw⟩ := joint_pair (F.proj i v) (F.proj i w) (hc i)
      exact ⟨J, fun b => by cases b <;> assumption⟩)
  exact ⟨W⟩

/-- A named product of commuting projections supplies the AND comparison question. -/
theorem and_wire (hN : 4 ≤ N) (v w u : V)
    (hc : ∀ i, Commute (F.X i v) (F.X i w))
    (hmul : ∀ i, F.X i u = F.X i v * F.X i w) :
    ∃ W : BooleanWiring (D := F.catalog N r) (![v, w, u] : Fin 3 → V),
      ∀ o, W.bit o 2 = (W.bit o 0 && W.bit o 1) := by
  let bit (o : Bool × Bool) : Fin 3 → Bool := ![o.1, o.2, o.1 && o.2]
  obtain ⟨W, hW⟩ := F.admit_bits N r (card_pair_le hN) (![v, w, u] : Fin 3 → V) bit (by
    intro i
    obtain ⟨J, hv, hw, hu⟩ := joint_and (F.proj i v) (F.proj i w) (hc i)
    refine ⟨J, ?_⟩
    intro a
    fin_cases a
    · exact hv
    · exact hw
    · change Reads J (F.X i u) (fun o => o.1 && o.2)
      rwa [hmul])
  refine ⟨W, fun o => ?_⟩
  obtain ⟨a, ha⟩ := hW o
  rw [ha]
  rfl

/-- A zero product supplies a comparison question in which an affirmative
second coordinate fixes the first coordinate as prescribed. -/
theorem separate_wire (hN : 4 ≤ N) (v w : V) (flip : Bool)
    (hkill : ∀ i, (if flip then 1 - F.X i v else F.X i v) * F.X i w = 0) :
    ∃ W : BooleanWiring (D := F.catalog N r) (pairCoords v w),
      ∀ o, W.bit o true = true → W.bit o false = flip := by
  let bit (o : Bool × Bool) (b : Bool) : Bool :=
    if b then o.2 else if o.2 then flip else o.1
  obtain ⟨W, hW⟩ := F.admit_bits N r (card_pair_le hN) (pairCoords v w) bit (by
    intro i
    obtain ⟨J, hv, hw⟩ := joint_separate (F.proj i v) (F.proj i w) flip (hkill i)
    exact ⟨J, fun b => by cases b <;> assumption⟩)
  refine ⟨W, fun o => ?_⟩
  obtain ⟨a, ha⟩ := hW o
  rw [ha]
  change a.2 = true → (if a.2 then flip else a.1) = flip
  intro hab
  simp [hab]

/-- The catalog separates the two indicated binary answers whenever every
member of the family satisfies the zero product. -/
theorem separates (hN : 4 ≤ N) (v w : V) (flip : Bool)
    (hkill : ∀ i, (if flip then 1 - F.X i v else F.X i v) * F.X i w = 0) :
    (F.catalog N r).Separates v flip w := by
  obtain ⟨W, hW⟩ := F.separate_wire N r hN v w flip hkill
  refine ⟨W.question, ?_⟩
  intro o ho
  let a : ↥((F.catalog N r).fibre W.question) := ⟨o, ho⟩
  cases hbit : W.bit a true
  · exact Or.inr (by simpa [pairCoords, hbit, a] using W.opposite a true)
  · exact Or.inl (by simpa [pairCoords, hW a hbit, a] using W.opposite a false)

/-- A signed product equation supplies a three-coordinate parity question. -/
theorem parity_wire (hN : 4 ≤ N) (coord : Fin 3 → V) (b : Bool)
    (hc : ∀ i, Commute (F.X i (coord 0)) (F.X i (coord 1)))
    (hp : ∀ i, (2 * F.X i (coord 0) - 1) * (2 * F.X i (coord 1) - 1) * (2 * F.X i (coord 2) - 1) = signed b 1) :
    ∃ W : BooleanWiring (D := F.catalog N r) coord,
      ∀ o, ([0, 1, 2] : List (Fin 3)).foldr (fun j c => Bool.xor (!(W.bit o j)) c) false = b := by
  let bit (o : Bool × Bool) : Fin 3 → Bool :=
    ![o.1, o.2, !(Bool.xor (Bool.xor (!o.1) (!o.2)) b)]
  obtain ⟨W, hW⟩ := F.admit_bits N r (card_pair_le hN) coord bit (by
    intro i
    obtain ⟨J, hv, hw, hu⟩ :=
      joint_parity (F.proj i (coord 0)) (F.proj i (coord 1)) (hc i) (F.X i (coord 2)) b (hp i)
    refine ⟨J, ?_⟩
    intro j
    fin_cases j <;> assumption)
  refine ⟨W, fun o => ?_⟩
  obtain ⟨⟨a, c⟩, ha⟩ := hW o
  rw [ha]
  cases a <;> cases c <;> cases b <;> decide

private theorem commute_of_signs {d : ℕ} {P Q : Mat d}
    (h : Commute (2 * P - 1) (2 * Q - 1)) : Commute P Q := by
  have recover (A : Mat d) : (1 / 2 : ℚ) • (1 + (2 * A - 1)) = A := by
    rw [show 1 + (2 * A - 1) = 2 * A by abel, two_mul, ← two_smul ℚ A, smul_smul]
    norm_num
  have hadd :
      (1 + (2 * P - 1)) * (1 + (2 * Q - 1)) = (1 + (2 * Q - 1)) * (1 + (2 * P - 1)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, h.eq]
    abel
  have hc : Commute ((1 / 2 : ℚ) • (1 + (2 * P - 1))) ((1 / 2 : ℚ) • (1 + (2 * Q - 1))) := by
    show _ * _ = _ * _
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hadd]
  simpa only [recover] using hc

/-- Actual magic squares of the named signs supply all six parity questions. -/
theorem magic_wire (hN : 4 ≤ N) (entry : Fin 3 → Fin 3 → V)
    (M : ∀ i, MagicSquare (Mat (n i)))
    (hs : ∀ i a b, (M i).entry a b = 2 * F.X i (entry a b) - 1) :
    Nonempty (MagicWiring (D := F.catalog N r) (entry 0 1) (entry 1 0)) := by
  have hrows (a : Fin 3) : ∃ W : BooleanWiring (D := F.catalog N r) (entry a),
      ∀ o, ([0, 1, 2] : List (Fin 3)).foldr
        (fun j b => Bool.xor (!(W.bit o j)) b) false = false := by
    have hc (i : I) := (M i).rowComm a 0 1
    have hp (i : I) := (M i).rowProduct a
    simp only [hs] at hc hp
    exact F.parity_wire N r hN (entry a) false (fun i => commute_of_signs (hc i)) hp
  have hcols (a : Fin 3) : ∃ W : BooleanWiring (D := F.catalog N r) (fun i => entry i a),
      ∀ o, ([0, 1, 2] : List (Fin 3)).foldr
        (fun j b => Bool.xor (!(W.bit o j)) b) false = decide (a = 2) := by
    have hc (i : I) := (M i).colComm 0 1 a
    have hp (i : I) := (M i).colProduct a
    simp only [hs] at hc hp
    exact F.parity_wire N r hN (fun i => entry i a) (decide (a = 2))
      (fun i => commute_of_signs (hc i)) (by
        intro i
        simpa [signed] using hp i)
  choose rows hr using hrows
  choose cols hc using hcols
  exact ⟨⟨entry, rfl, rfl, rows, cols, hr, hc⟩⟩

/-- A named orthogonal sum supplies a disjoint-union question. -/
theorem union_wire {T : Type} [Fintype T] [DecidableEq T]
    (hN : Fintype.card T + 1 ≤ N) (d : V) (x : T → V)
    (hs : ∀ i, F.X i d = ∑ t, F.X i (x t))
    (ho : ∀ i t u, t ≠ u → F.X i (x t) * F.X i (x u) = 0) :
    ∃ W : BooleanWiring (D := F.catalog N r) (fun b : Option T => b.elim d x),
      ∀ o, (∑ t, if W.bit o (some t) then (1 : ℕ) else 0) =
        if W.bit o none then 1 else 0 := by
  let bit (o b : Option T) : Bool :=
    match b with
    | none => o.isSome
    | some t => decide (o = some t)
  have hcard : Fintype.card (Option T) ≤ N := by
    simpa only [Fintype.card_option] using hN
  obtain ⟨W, hW⟩ := F.admit_bits N r hcard (fun b : Option T => b.elim d x) bit (by
    intro i
    obtain ⟨J, hJ⟩ := joint_union (fun t => F.X i (x t)) (fun t => F.proj i (x t)) (ho i)
    refine ⟨J, ?_⟩
    intro a
    cases a with
    | none =>
      change Reads J (F.X i d) Option.isSome
      rw [hs i]
      exact hJ none
    | some t => exact hJ (some t))
  refine ⟨W, fun o => ?_⟩
  obtain ⟨a, ha⟩ := hW o
  rw [ha]
  exact union_count a

end
end Networks.Dove.Family
