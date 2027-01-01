import Networks.MatrixWitnessRanks

/-! The finite level geometry and transport of the last fraction. -/

noncomputable section

namespace Networks.MatrixWitness

open Matrix
open scoped Matrix

variable {N : ℕ} {size : Fin (N + 1) → ℕ}
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

abbrev Space (size : Fin (N + 1) → ℕ) (Ω : Type*) := Work size × Ω

def atLevel (n : Fin (N + 1)) (v : Space size Ω) : Prop := v.1.1 = n

instance atLevelDecidable (n : Fin (N + 1)) :
    DecidablePred (atLevel (size := size) (Ω := Ω) n) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

def levelCoordinates (n : Fin (N + 1)) :
    Fin (size n) × Ω ≃ {v : Space size Ω // atLevel n v} where
  toFun x := ⟨(⟨n, x.1⟩, x.2), rfl⟩
  invFun x := ⟨cast (congrArg (fun i => Fin (size i)) x.property) x.val.1.2, x.val.2⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨⟨m, j⟩, o⟩, hm⟩
    change m = n at hm
    subst m
    rfl

omit [DecidableEq Ω] in
theorem level_card (n : Fin (N + 1)) :
    Fintype.card {v : Space size Ω // atLevel n v} = size n * Fintype.card Ω := by
  rw [← Fintype.card_congr (levelCoordinates n), Fintype.card_prod, Fintype.card_fin]

variable (hs : ∀ n : Fin N, size n.castSucc = 2 * size n.succ)

def parentCoordinate (s : Fin 2) (v : {v : Space size Ω // v.1.1 ≠ 0}) : Space size Ω :=
  ((branches size hs (s, ⟨v.val.1, v.property⟩)).val, v.val.2)

omit [Fintype Ω] [DecidableEq Ω] in
theorem parent_level (s : Fin 2) (v : {v : Space size Ω // v.1.1 ≠ 0}) :
    (parentCoordinate hs s v).1.1.val + 1 = v.val.1.1.val :=
  branch_level size hs s ⟨v.val.1, v.property⟩

omit [Fintype Ω] [DecidableEq Ω] in
theorem parent_not_last (s : Fin 2) (v : {v : Space size Ω // v.1.1 ≠ 0}) :
    (parentCoordinate hs s v).1.1 ≠ Fin.last N :=
  (branches size hs (s, ⟨v.val.1, v.property⟩)).property

omit [Fintype Ω] [DecidableEq Ω] in
theorem parent_injective :
    Function.Injective (fun sv : Fin 2 × {v : Space size Ω // v.1.1 ≠ 0} =>
      parentCoordinate hs sv.1 sv.2) := by
  rintro ⟨s, ⟨⟨x, a⟩, hx⟩⟩ ⟨t, ⟨⟨y, b⟩, hy⟩⟩ h
  have he : branches size hs (s, ⟨x, hx⟩) = branches size hs (t, ⟨y, hy⟩) :=
    Subtype.ext (congrArg Prod.fst h)
  obtain ⟨hst, hxy⟩ := Prod.mk.inj ((branches size hs).injective he)
  have hab : a = b := congrArg (fun v : Space size Ω => v.2) h
  exact Prod.ext hst (Subtype.ext (Prod.ext (congrArg Subtype.val hxy) hab))

/-- The receiving coordinates that carry either copy of the next fraction. -/
def carrySupport (p : Space size Ω → Prop) (v : Space size Ω) : Prop :=
  ∃ (s : Fin 2) (u : {v : Space size Ω // v.1.1 ≠ 0}), p u.val ∧ parentCoordinate hs s u = v

instance carrySupportDecidable (p : Space size Ω → Prop) :
    DecidablePred (carrySupport hs p) :=
  Classical.decPred _

omit [Fintype Ω] [DecidableEq Ω] in
theorem carrySupport_not_last (p : Space size Ω → Prop) (v : Space size Ω)
    (h : carrySupport hs p v) : v.1.1 ≠ Fin.last N := by
  obtain ⟨s, u, _, rfl⟩ := h
  exact parent_not_last hs s u

omit [Fintype Ω] [DecidableEq Ω] in
theorem carry_level_equiv (p : Space size Ω → Prop) (n : Fin N) :
    Nonempty
      (Fin 2 × {v : Space size Ω // atLevel n.succ v ∧ p v} ≃
        {v : Space size Ω // atLevel n.castSucc v ∧ carrySupport hs p v}) := by
  let src (v : {v : Space size Ω // atLevel n.succ v ∧ p v}) :
      {v : Space size Ω // v.1.1 ≠ 0} :=
    ⟨v.val, v.property.1.trans_ne (Fin.succ_ne_zero n)⟩
  have src_inj : Function.Injective src :=
    fun _ _ h => Subtype.ext (congrArg (fun v : {v : Space size Ω // v.1.1 ≠ 0} => v.val) h)
  let f (sv : Fin 2 × {v : Space size Ω // atLevel n.succ v ∧ p v}) :
      {v : Space size Ω // atLevel n.castSucc v ∧ carrySupport hs p v} :=
    ⟨parentCoordinate hs sv.1 (src sv.2), by
      refine ⟨?_, ⟨sv.1, src sv.2, sv.2.property.2, rfl⟩⟩
      have ht := parent_level hs sv.1 (src sv.2)
      exact Fin.ext (by
        have hv : sv.2.val.1.1.val = n.val + 1 := congrArg Fin.val sv.2.property.1
        change (parentCoordinate hs sv.1 (src sv.2)).1.1.val = n.val
        change (parentCoordinate hs sv.1 (src sv.2)).1.1.val + 1 = sv.2.val.1.1.val at ht
        omega)⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((parent_injective (Ω := Ω) hs) (congrArg Subtype.val h))
    exact Prod.ext h₁ (src_inj h₂)
  · rintro ⟨v, hv, s, u, hu, rfl⟩
    have huLevel : atLevel n.succ u.val := by
      have ht := parent_level hs s u
      apply Fin.ext
      change (parentCoordinate hs s u).1.1 = n.castSucc at hv
      simp only [hv, Fin.val_castSucc] at ht
      exact ht.symm
    exact ⟨(s, ⟨u.val, huLevel, hu⟩), rfl⟩

theorem carry_level_card (p : Space size Ω → Prop) [DecidablePred p] (n : Fin N) :
    Fintype.card {v // atLevel n.castSucc v ∧ carrySupport hs p v} =
      2 * Fintype.card {v // atLevel n.succ v ∧ p v} := by
  obtain ⟨e⟩ := carry_level_equiv hs p n
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem branch_iff_parent {s : Fin 2} {i : Space size Ω}
    (h : branchSupport hs s i.1) (u : {v : Space size Ω // v.1.1 ≠ 0}) :
    parentCoordinate hs s u = i ↔ u.val = ((branchEquiv hs s ⟨i.1, h⟩).val, i.2) := by
  let v : {v : Space size Ω // v.1.1 ≠ 0} :=
    ⟨((branchEquiv hs s ⟨i.1, h⟩).val, i.2), (branchEquiv hs s ⟨i.1, h⟩).property⟩
  have he : parentCoordinate hs s v = i := by
    have hh := congrArg Subtype.val ((branchEquiv hs s).symm_apply_apply ⟨i.1, h⟩)
    exact Prod.ext hh rfl
  constructor
  · intro hu
    have hv : (s, u) = (s, v) := @parent_injective N size Ω hs (s, u) (s, v) (hu.trans he.symm)
    exact congrArg (fun w : Fin 2 × {v : Space size Ω // v.1.1 ≠ 0} => w.2.val) hv
  · intro hv
    have hv' : u = v := Subtype.ext hv
    exact hv' ▸ he

theorem carry_iff_branches (p : Space size Ω → Prop) (i : Space size Ω) :
    carrySupport hs p i ↔
      (∃ h : branchSupport hs 0 i.1, p ((branchEquiv hs 0 ⟨i.1, h⟩).val, i.2)) ∨
      (∃ h : branchSupport hs 1 i.1, p ((branchEquiv hs 1 ⟨i.1, h⟩).val, i.2)) := by
  constructor
  · rintro ⟨s, u, hp, hu⟩
    have he : branchSupport hs s i.1 := ⟨⟨u.val.1, u.property⟩,
      congrArg (fun v : Space size Ω => v.1) hu⟩
    have hu' := (branch_iff_parent hs he u).mp hu
    fin_cases s
    · exact Or.inl ⟨he, hu' ▸ hp⟩
    · exact Or.inr ⟨he, hu' ▸ hp⟩
  · intro hh
    have aux (s : Fin 2) (h : branchSupport hs s i.1)
        (hp : p ((branchEquiv hs s ⟨i.1, h⟩).val, i.2)) : carrySupport hs p i := by
      let v := branchEquiv hs s ⟨i.1, h⟩
      exact ⟨s, ⟨(v.val, i.2), v.property⟩, hp, (branch_iff_parent hs h _).mpr rfl⟩
    rcases hh with ⟨h, hp⟩ | ⟨h, hp⟩
    · exact aux 0 h hp
    · exact aux 1 h hp

theorem spatialCarry (p : Space size Ω → Prop) [DecidablePred p] :
    spatialBranch hs 0 * mask p * (spatialBranch hs 0)ᵀ +
      spatialBranch hs 1 * mask p * (spatialBranch hs 1)ᵀ = mask (carrySupport hs p) := by
  simp only [mask, spatialBranch_diagonal, diagonal_add]
  apply congrArg diagonal
  funext i
  have himp := carry_iff_branches hs p i
  have hdis := branch_disjoint hs (by decide : (0 : Fin 2) ≠ 1) i.1
  by_cases h0 : branchSupport hs 0 i.1 <;> by_cases h1 : branchSupport hs 1 i.1
  · exact (hdis ⟨h0, h1⟩).elim
  · have hh : carrySupport hs p i ↔ p ((branchEquiv hs 0 ⟨i.1, h0⟩).val, i.2) := by
      constructor
      · intro hh
        rcases himp.mp hh with ⟨_, hp⟩ | ⟨hs', _⟩
        · exact hp
        · exact (h1 hs').elim
      · intro hp
        exact himp.mpr (Or.inl ⟨h0, hp⟩)
    simp [h0, h1, hh]
  · have hh : carrySupport hs p i ↔ p ((branchEquiv hs 1 ⟨i.1, h1⟩).val, i.2) := by
      constructor
      · intro hh
        rcases himp.mp hh with ⟨hs', _⟩ | ⟨_, hp⟩
        · exact (h0 hs').elim
        · exact hp
      · intro hp
        exact himp.mpr (Or.inr ⟨h1, hp⟩)
    simp [h0, h1, hh]
  · have hh : ¬carrySupport hs p i := fun hi =>
      (himp.mp hi).elim (fun ⟨h, _⟩ => h0 h) (fun ⟨h, _⟩ => h1 h)
    simp [h0, h1, hh]

end Networks.MatrixWitness
