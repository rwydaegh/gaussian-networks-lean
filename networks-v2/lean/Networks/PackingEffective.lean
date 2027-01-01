import Networks.PackingEffectiveBase

/-! Uniform access to all edges of the packing graph. The algorithm tests
the two vertex labels directly and searches only the fixed palettes. -/

namespace Networks.Packing.TestAccess

section Logic

variable {α : Type} [Primcodable α] {p q : α → Prop}

private theorem both (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun z => p z ∧ q z) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr ⟨_, Primrec.and.to_comp.comp hf hg, by
    funext z; simp⟩

private theorem either (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun z => p z ∨ q z) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr ⟨_, Primrec.or.to_comp.comp hf hg, by
    funext z; simp⟩

private theorem finiteExists {I : Type} [Fintype I] {P : α → I → Prop}
    (h : ∀ i, ComputablePred (fun z => P z i)) :
    ComputablePred (fun z => ∃ i, P z i) := by
  classical
  have aux (s : Finset I) : ComputablePred (fun z => ∃ i ∈ s, P z i) := by
    induction s using Finset.induction_on with
    | empty => exact ComputablePred.computable_iff.mpr ⟨_, Computable.const false, by
        funext z; simp⟩
    | @insert a s _ ih => exact (either (h a) ih).of_eq (fun z => by simp)
  exact (aux Finset.univ).of_eq (fun z => by simp)

private theorem eqNat {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun z => f z = g z) :=
  (Primrec.eq.decide.to_comp.comp hf hg).computablePred

private theorem ltNat {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun z => f z < g z) :=
  (Primrec.nat_lt.decide.to_comp.comp hf hg).computablePred

private theorem isTrue {f : α → Bool} (hf : Computable f) :
    ComputablePred (fun z => f z = true) :=
  ComputablePred.computable_iff.mpr ⟨f,hf,rfl⟩

end Logic

variable {n : ℕ → ℕ} {m k : ℕ} {S : ∀ e, Test (Fin (n e)) (fun _ => Fin m) k}
  (T : TestAccess S)

private abbrev Query := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Clique edges, filler edges, answer-to-anchor edges, anchor comparisons,
and forbidden answer pairs, in the same order as in `Test.OldRel`. -/
private def accepts (e x i a y j b : ℕ) : Prop :=
  (x = y ∧ i = j ∧ a < b) ∨
  (x = y ∧ j = 0 ∧ i = b + 1 ∧ ¬ ∃ r : Fin m, T.color (e,x,r) = a) ∨
  (x = y ∧ j = 0 ∧ ∃ t : Slot k, i = t.val + 1 ∧ b ≠ t.val ∧
    ∃ r : Fin m, T.color (e,x,r) = a ∧
      ∃ h : Fin k, T.color (e,x,r) = h.val ∧ b ≠ (t.succAbove h).val) ∨
  (T.H (e,x,y) = true ∧ i = 0 ∧ j = 0 ∧ a ≠ b) ∨
  (T.H (e,x,y) = true ∧ i = j ∧ i ≠ 0 ∧ ∃ r s : Fin m,
    T.forbidden (e,x,y,r,s) = true ∧ T.color (e,x,r) = a ∧ T.color (e,y,s) = b)

private def query (z : Query) : Prop :=
  T.accepts z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2

private theorem query_comp : ComputablePred T.query := by
  have he : Computable (fun z : Query => z.1) := Computable.fst
  have hx : Computable (fun z : Query => z.2.1) := Computable.fst.comp Computable.snd
  have hi : Computable (fun z : Query => z.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ha : Computable (fun z : Query => z.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hy : Computable (fun z : Query => z.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd)))
  have hj : Computable (fun z : Query => z.2.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hb : Computable (fun z : Query => z.2.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hH := isTrue (T.H_comp.comp (he.pair (hx.pair hy)))
  have h0 := Computable.const (α := Query) (0 : ℕ)
  have hc (r : Fin m) := T.color_comp.comp (he.pair (hx.pair (Computable.const r.val)))
  have hd (s : Fin m) := T.color_comp.comp (he.pair (hy.pair (Computable.const s.val)))
  unfold query accepts
  refine either (both (eqNat hx hy) (both (eqNat hi hj) (ltNat ha hb))) ?_
  refine either (both (eqNat hx hy) (both (eqNat hj h0) (both
    (eqNat hi (Computable.succ.comp hb)) (ComputablePred.not ?_)))) ?_
  · exact finiteExists fun r => eqNat (hc r) ha
  refine either (both (eqNat hx hy) (both (eqNat hj h0) ?_)) ?_
  · apply finiteExists
    intro t
    refine both (eqNat hi (Computable.const _)) (both (eqNat hb (Computable.const _)).not ?_)
    apply finiteExists
    intro r
    refine both (eqNat (hc r) ha) ?_
    exact finiteExists fun h => both (eqNat (hc r) (Computable.const h.val))
      (eqNat hb (Computable.const (t.succAbove h).val)).not
  refine either (both hH (both (eqNat hi h0) (both (eqNat hj h0) (eqNat ha hb).not)))
    (both hH (both (eqNat hi hj) (both (eqNat hi h0).not ?_)))
  apply finiteExists
  intro r
  apply finiteExists
  intro s
  exact both (isTrue (T.forbidden_comp.comp (he.pair
    (hx.pair (hy.pair ((Computable.const r.val).pair (Computable.const s.val)))))))
    (both (eqNat (hc r) ha) (eqNat (hd s) hb))

private theorem idx_eq {L : ℕ} (i j : Option (Fin L)) : idx i = idx j ↔ i = j := by
  cases i <;> cases j <;> simp [idx, Fin.ext_iff]

private theorem idx_zero {L : ℕ} (i : Option (Fin L)) : idx i = 0 ↔ i = none :=
  idx_eq i none

private theorem idx_some {L : ℕ} (i : Option (Fin L)) (b : Fin L) :
    idx i = b.val + 1 ↔ i = some b := idx_eq i (some b)

private theorem eq_slot (r : Fin k) (s : Slot k) :
    r.val = s.val ↔ r.castSucc = s := by rw [Fin.ext_iff]; rfl

private theorem accepts_iff (e : ℕ) (x : Fin (n e)) (i : Option (Slot k)) (a : Slot k)
    (y : Fin (n e)) (j : Option (Slot k)) (b : Slot k) :
    T.accepts e x (idx i) a y (idx j) b ↔ (((x,i),a),((y,j),b)) ∈ (S e).oldEdges := by
  rw [Test.mem_oldEdges]
  simp only [accepts, T.H_iff, T.forbidden_iff, T.color_eq, idx_eq, idx_zero, idx_some,
    ne_eq, Fin.val_inj, eq_slot, ← Fin.lt_def]
  constructor
  · rintro (⟨rfl,rfl,hab⟩ | ⟨rfl,rfl,rfl,hf⟩ |
      ⟨rfl,rfl,t,rfl,hbt,r,hr,_,rfl,hbr⟩ | ⟨hH,rfl,rfl,hab⟩ | ⟨hH,rfl,hi,r,s,hf,hr,hs⟩)
    · exact Or.inl ⟨(x,i),a,b,hab,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨x,b,a,hf,rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x,t,r,b,hbt,hbr,by rw [← hr]; rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x,y,a,b,hH,hab,rfl,rfl⟩)))
    · cases i with
      | none => exact (hi rfl).elim
      | some t =>
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨x,y,t,r,s,hH,hf,by rw [← hr]; rfl,by rw [← hs]; rfl⟩)))
  · intro h
    rcases h with ⟨⟨z,l⟩,s,r,hsr,hv,hw⟩ | ⟨z,t,s,hf,hv,hw⟩ |
      ⟨z,t,r,u,hne,hnu,hv,hw⟩ | ⟨z,w,t,u,hH,hne,hv,hw⟩ | ⟨z,w,t,r,s,hH,hf,hv,hw⟩
    all_goals
      simp only [Test.answer, copy, anchor, Prod.mk.injEq] at hv hw
      rcases hv with ⟨⟨rfl,rfl⟩,rfl⟩
      rcases hw with ⟨⟨rfl,rfl⟩,rfl⟩
    · exact Or.inl ⟨rfl,rfl,hsr⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,hf⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,t,rfl,hne,r,rfl,_,rfl,hnu⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hH,rfl,rfl,hne⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hH,rfl,by simp,r,s,hf,rfl,rfl⟩)))

/-- The transformation is uniform over the question count and over the
instance number. The palette and the answer alphabet may have any fixed sizes. -/
noncomputable def graph : GraphAccess (fun e => (S e).oldEdges) := by
  classical
  exact {
    count_comp := T.count_comp
    adj := fun z => decide (T.query z)
    adj_comp := T.query_comp.decide
    adj_iff := fun e x i a y j b => decide_eq_true_iff.trans (T.accepts_iff e x i a y j b)
  }

end Networks.Packing.TestAccess
