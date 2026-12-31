import Capacity.EncodeSites
import Capacity.EffectiveData
import Capacity.SiteInput

/-! A uniform family of signed single-projection objectives yields sparse game data. -/

noncomputable section

namespace Capacity

open Nat.Partrec (Code)
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Uniform input to the copy and complement construction. Its gap, number of
couplings, operator-norm bound, and entry alphabets are independent of the code. -/
structure SingleInput (q : ℕ) where
  m : Code → ℕ
  positive : ∀ c, 0 < m c
  mComputable : Computable m
  a : Code → ℚ
  U : ∀ c, Matrix (Fin (m c)) (Fin (m c)) ℚ
  M : ∀ c, Fin q → Matrix (Fin (m c)) (Fin (m c)) ℚ
  signs : Code → Fin q → Bool
  γ : ℚ
  gap : 0 < γ
  opBound : ℝ
  M_bound : ∀ c j, ‖(Rat.castHom ℝ).mapMatrix (M c j)‖ ≤ opBound
  U_diag : ∀ c x y, x ≠ y → U c x y = 0
  M_partial : ∀ c j, EncodeBlocks.PartialPermutation (M c j)
  M_nonneg : ∀ c j x y, 0 ≤ M c j x y
  uValues : Finset ℚ
  mValues : Finset ℚ
  uEntries : ∀ c x y, U c x y ∈ uValues
  mEntries : ∀ c j x y, M c j x y ∈ mValues
  yes : ∀ c, (c.eval 0).Dom → ∃ k : ℕ, 0 < k ∧
    ∃ P : Matrix (Fin (m c) × Fin k) (Fin (m c) × Fin k) ℝ, Edge.IsProjection P ∧
      Ties.objective (a c : ℝ) (EncodeSites.replicate (m c) k (U c)) P
        (fun j => EncodeSites.replicate (m c) k (M c j)) (signs c) = 0
  no : ∀ c, ¬ (c.eval 0).Dom → ∀ k : ℕ, 0 < k →
    ∀ P : Matrix (Fin (m c) × Fin k) (Fin (m c) × Fin k) ℝ, Edge.IsProjection P →
      Ties.objective (a c : ℝ) (EncodeSites.replicate (m c) k (U c)) P
        (fun j => EncodeSites.replicate (m c) k (M c j)) (signs c) ≤ -(γ : ℝ)

namespace SingleInput

variable {q : ℕ} (h : SingleInput q)

abbrev siteCount (q : ℕ) : ℕ := 2 * (Fintype.card (Fin q) + 1)

private theorem ties_exist : ∃ n : ℕ, 0 < n ∧
    3 * (Fintype.card (Fin q) : ℝ) ^ 2 * h.opBound ^ 4 / (n : ℝ) ^ 2 ≤ (h.γ : ℝ) / 2 :=
  Ties.exists_tie_strength (Fin q) h.opBound h.γ (by exact_mod_cast h.gap)

/-- One tie weight for all codes in the family. -/
def tieStrength : ℚ := (Classical.choose h.ties_exist : ℕ)

private theorem tie_pos : 0 < h.tieStrength := by
  unfold tieStrength
  exact_mod_cast (Classical.choose_spec h.ties_exist).1

private theorem tie_error :
    3 * (Fintype.card (Fin q) : ℝ) ^ 2 * h.opBound ^ 4 / (h.tieStrength : ℝ) ^ 2 ≤ (h.γ : ℝ) / 2 := by
  simpa only [tieStrength, Rat.cast_natCast] using (Classical.choose_spec h.ties_exist).2

abbrev coupling (c : Code) : EncodeBlocks.Couplings (siteCount q) (h.m c) :=
  EncodeSites.rationalCouplings h.tieStrength (h.M c) (h.signs c)

abbrev field (c : Code) : EncodeBlocks.Fields (siteCount q) (h.m c) :=
  EncodeSites.rationalFields (h.U c) (h.M c) (h.signs c)

abbrev threshold (c : Code) : ℚ :=
  EncodeSites.rationalBaseline (Fin q) (h.a c) h.tieStrength

abbrev data (c : Code) : Data (siteCount q) :=
  EncodeBlocks.data (h.positive c) (h.coupling c) (h.field c) (h.threshold c)

theorem game (c : Code) : (h.data c).Game c (h.γ / 2) :=
  EncodeSites.rational_game (h.positive c) (h.a c) h.tieStrength h.γ h.opBound
    (h.U c) (h.M c) (h.signs c) c
    (EncodeSites.field_offdiag_of_partial _ _ _ (h.U_diag c) (h.M_partial c))
    h.tie_pos (fun k _ j => (EncodeSites.replicate_norm_le k _).trans (h.M_bound c j))
    h.tie_error (h.yes c) (h.no c)

private theorem dim : 0 < siteCount q := by unfold siteCount; omega

private theorem parity : Even (siteCount q) := ⟨_, two_mul _⟩

/-- Allowed entries of the unscaled couplings at the sites. -/
def couplingAlphabet : Finset ℚ := insert 0 (insert (-h.tieStrength) (h.mValues.image Neg.neg))

/-- Possible squared entries, including zero even if no coefficient is present. -/
private def gramAlphabet : Finset ℚ := insert 0 (h.mValues.image (fun r => r ^ 2))

private def correctionAlphabet : Finset ℚ :=
  h.gramAlphabet ∪ (h.gramAlphabet.image Neg.neg)

/-- The possible sums of a fixed number of terms from one finite set. -/
private def sumAlphabet (S : Finset ℚ) : ℕ → Finset ℚ
  | 0 => {0}
  | n+1 => (S ×ˢ sumAlphabet S n).image (fun x => x.1 + x.2)

private theorem sumAlphabet_mem {S : Finset ℚ} {n : ℕ} (a : Fin n → ℚ)
    (ha : ∀ j, a j ∈ S) : (∑ j, a j) ∈ sumAlphabet S n := by
  induction n with
  | zero => simp [sumAlphabet]
  | succ n ih =>
    rw [Fin.sum_univ_succ, sumAlphabet]
    exact Finset.mem_image.mpr ⟨(a 0, ∑ i : Fin n, a i.succ),
      Finset.mem_product.mpr ⟨ha 0, ih _ (fun j => ha j.succ)⟩, rfl⟩

/-- Allowed entries of the fields at the sites. -/
def fieldAlphabet : Finset ℚ := h.correctionAlphabet ∪
  ((h.uValues ×ˢ sumAlphabet h.correctionAlphabet q).image (fun x => x.1 + x.2))

private theorem sum_sq_mem (c : Code) (a : Fin (h.m c) → ℚ)
    (ha : ∀ i, a i ∈ h.mValues)
    (hs : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) :
    (∑ i, a i ^ 2) ∈ h.gramAlphabet := by
  by_cases hx : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_eq_single i (fun j _ hj => by
      have hz : a j = 0 := by
        by_contra hn
        exact hj (hs j i hn hi)
      simp [hz]) (by simp)]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ha i, rfl⟩)
  · push Not at hx
    simp [hx, gramAlphabet]

private theorem left_gram (c : Code) (j : Fin q) (x : Fin (h.m c)) :
    (h.M c j * (h.M c j)ᵀ) x x ∈ h.gramAlphabet := by
  simp only [Matrix.mul_apply, transpose_apply, ← pow_two]
  exact h.sum_sq_mem c _ (fun i => h.mEntries c j x i) ((h.M_partial c j).1 x)

private theorem right_gram (c : Code) (j : Fin q) (x : Fin (h.m c)) :
    ((h.M c j)ᵀ * h.M c j) x x ∈ h.gramAlphabet := by
  simp only [Matrix.mul_apply, transpose_apply, ← pow_two]
  exact h.sum_sq_mem c _ (fun i => h.mEntries c j i x) ((h.M_partial c j).2 x)

theorem field_entries (c : Code) (i : Fin (siteCount q)) (x : Fin (h.m c)) :
    h.field c i x ∈ h.fieldAlphabet := by
  change EncodeSites.field (h.U c) (h.M c) (h.signs c) ((EncodeSites.siteEquiv (Fin q)).symm i) x x ∈ _
  generalize (EncodeSites.siteEquiv (Fin q)).symm i = s
  obtain ⟨j,b⟩ := s
  cases j with
  | none =>
    cases b
    · simp only [EncodeSites.field, Matrix.add_apply, Matrix.sum_apply]
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      let f (j : Fin q) := ((if h.signs c j then (1 : ℚ) else -1) •
        (h.M c j * (h.M c j)ᵀ)) x x
      refine ⟨(h.U c x x, ∑ j, f j), Finset.mem_product.mpr
        ⟨h.uEntries c x x, sumAlphabet_mem f ?_⟩, rfl⟩
      intro j
      have hm := h.left_gram c j x
      cases hb : h.signs c j
      · simp only [f, hb, Bool.false_eq_true, ite_false, neg_smul, one_smul, Matrix.neg_apply]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, hm, by simp⟩))
      · simp only [f, hb, ite_true, one_smul]
        exact Finset.mem_union.mpr (Or.inl hm)
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _)))
  | some j =>
    simp only [EncodeSites.field]
    split
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨_, h.right_gram c j x, (Matrix.neg_apply _ _ _).symm⟩))
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _)))

private theorem coupling_entries (c : Code) (i j : Fin (siteCount q)) (x y : Fin (h.m c)) :
    h.coupling c i j x y ∈ h.couplingAlphabet :=
  EncodeSites.rational_coupling_entry h.tieStrength _ _ h.couplingAlphabet
    (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (fun s u v => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨_, h.mEntries c s u v, rfl⟩))) i j x y

/-- The uniform rational site construction has the required diagonal levels,
nonpositive sparse couplings, and fixed finite coefficient alphabets. -/
theorem construction (c : Code) :
    Promise.Construction (EncodeBlocks.levels (dim (q := q)))
      (EncodeBlocks.bAlphabet (siteCount q) h.couplingAlphabet) (insert 0 h.fieldAlphabet)
      (siteCount q) (h.data c) :=
  EncodeBlocks.construction (h.positive c) _ _ _ dim _ _
    (fun i j _ => EncodeSites.rational_coupling_partial _ _ _ (h.M_partial c) i j)
    (fun i j _ => EncodeSites.rational_coupling_nonpos _ _ _ h.tie_pos.le (h.M_nonneg c) i j)
    (fun i j _ => h.coupling_entries c i j) (h.field_entries c)

/-- Effective access to the rational construction suffices to obtain the
offset and the canonical channel encoding. -/
theorem sparseGameInput (effective : EffectiveData h.data) : SparseGameInput :=
  ⟨siteCount q, h.data, h.γ / 2, _, _, _, _, effective.sparseGames dim parity
    (by positivity [h.gap]) h.game h.construction
    (fun c => EncodeBlocks.comm (h.positive c) _ _ _)
    (fun c => EncodeBlocks.skew (h.positive c) _ _ _)
    (fun c => EncodeBlocks.distinct (h.positive c) _ _ _ dim)⟩

/-- Effective access to the original rational entries. Accessors may use
arbitrary padding outside their valid index ranges. -/
structure Effective where
  aCode : Code → QCode
  uCode : Code × ℕ × ℕ → QCode
  mCode : Code × ℕ × ℕ × ℕ → QCode
  signCode : Code × ℕ → Bool
  aComp : Computable aCode
  uComp : Computable uCode
  mComp : Computable mCode
  signComp : Computable signCode
  aVal : ∀ c, (aCode c).val = h.a c
  uVal : ∀ c (x y : Fin (h.m c)), (uCode (c,x.val,y.val)).val = h.U c x y
  mVal : ∀ c (j : Fin q) (x y : Fin (h.m c)), (mCode (c,j.val,x.val,y.val)).val = h.M c j x y
  signVal : ∀ c (j : Fin q), signCode (c,j.val) = h.signs c j

namespace Effective

set_option maxHeartbeats 1200000

variable {h}

private theorem chooseComp {A D : Type*} [Primcodable A] [Primcodable D]
    {p : A → Prop} [DecidablePred p] {x y : A → D}
    (hp : Computable (fun a => decide (p a))) (hx : Computable x) (hy : Computable y) :
    Computable (fun a => if p a then x a else y a) :=
  (hp.cond hx hy).of_eq (fun a => by by_cases ha : p a <;> simp [ha])

private theorem boundedComp {A D : Type*} [Primcodable A] [Primcodable D]
    {n : ℕ} (f : Fin n → A → D) (hf : ∀ j, Computable (f j))
    (index : A → ℕ) (hi : Computable index) (fallback : A → D) (hz : Computable fallback) :
    Computable (fun a => if h : index a < n then f ⟨index a,h⟩ a else fallback a) := by
  induction n with
  | zero => simpa only [Nat.not_lt_zero, dite_false] using hz
  | succ n ih =>
    have htest := Primrec.eq.decide.to_comp.comp hi (Computable.const n)
    refine (chooseComp htest (hf (Fin.last n))
      (ih (fun j => f j.castSucc) (fun j => hf _) )).of_eq fun a => ?_
    by_cases he : index a = n
    · simp [he, Fin.last]
    · by_cases hl : index a < n
      · simp [he, hl, Nat.lt_succ_of_lt hl, Fin.castSucc, Fin.castAdd]
      · have hh : ¬ index a < n + 1 := by omega
        simp [he, hl, hh]

private def negateCode (x : QCode) : QCode := QCode.mul (QCode.ofRat (-1)) x

private theorem negateComp : Computable negateCode :=
  QCode.mul_comp.comp (Computable.const _) Computable.id

@[simp] private theorem negateVal (x : QCode) : (negateCode x).val = -x.val := by
  simp [negateCode, QCode.val_mul]

private abbrev Entry := Code × ℕ × ℕ
private abbrev Diag := Code × ℕ

variable (e : Effective h)

private def signAt (j : Fin q) (c : Code) := e.signCode (c,j.val)

private theorem signAtComp (j : Fin q) : Computable (e.signAt j) :=
  e.signComp.comp (Computable.id.pair (Computable.const j.val))

private def tieAt (h : SingleInput q) (p : Entry) : QCode :=
  if p.2.1 = p.2.2 then QCode.ofRat (-h.tieStrength) else QCode.ofRat 0

private theorem tieAtComp : Computable (tieAt h) :=
  chooseComp (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)) (Computable.const _) (Computable.const _)

private def forwardAt (s t : EncodeSites.Site (Fin q)) (p : Entry) : QCode :=
  match s,t with
  | (none,false),(none,true) => tieAt h p
  | (none,true),(some _,false) => tieAt h p
  | (some i,false),(some j,true) => if i = j then tieAt h p else QCode.ofRat 0
  | (none,false),(some j,b) => if b = e.signAt j p.1 then negateCode (e.mCode (p.1,j.val,p.2)) else QCode.ofRat 0
  | _,_ => QCode.ofRat 0

set_option backward.isDefEq.respectTransparency false in
private theorem forwardAtComp (s t : EncodeSites.Site (Fin q)) : Computable (e.forwardAt s t) := by
  have hs (j : Fin q) (b : Bool) : Computable (fun p : Entry =>
      if b = e.signAt j p.1 then negateCode (e.mCode (p.1,j.val,p.2)) else QCode.ofRat 0) :=
    chooseComp (Primrec.eq.decide.to_comp.comp (Computable.const b) ((e.signAtComp j).comp Computable.fst))
      (negateComp.comp (e.mComp.comp (Computable.fst.pair
        ((Computable.const j.val).pair Computable.snd)))) (Computable.const _)
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  cases i <;> cases a <;> cases j <;> cases b
  case none.false.none.false => exact Computable.const (QCode.ofRat 0)
  case none.false.none.true => exact tieAtComp (h := h)
  case none.false.some.false j => exact hs j false
  case none.false.some.true j => exact hs j true
  case none.true.none.false => exact Computable.const (QCode.ofRat 0)
  case none.true.none.true => exact Computable.const (QCode.ofRat 0)
  case none.true.some.false => exact tieAtComp (h := h)
  case none.true.some.true => exact Computable.const (QCode.ofRat 0)
  case some.false.none.false => exact Computable.const (QCode.ofRat 0)
  case some.false.none.true => exact Computable.const (QCode.ofRat 0)
  case some.false.some.false => exact Computable.const (QCode.ofRat 0)
  case some.false.some.true i j =>
    change Computable (fun p : Entry => if i = j then tieAt h p else QCode.ofRat 0)
    by_cases hij : i = j
    · simpa only [hij, ite_true] using (tieAtComp (h := h))
    · simpa only [hij, ite_false] using (Computable.const (QCode.ofRat 0) : Computable (fun _ : Entry => _))
  case some.true.none.false => exact Computable.const (QCode.ofRat 0)
  case some.true.none.true => exact Computable.const (QCode.ofRat 0)
  case some.true.some.false => exact Computable.const (QCode.ofRat 0)
  case some.true.some.true => exact Computable.const (QCode.ofRat 0)

set_option backward.isDefEq.respectTransparency false in
private theorem forwardAtVal (c : Code) (s t : EncodeSites.Site (Fin q)) (x y : Fin (h.m c)) :
    (e.forwardAt s t (c,x.val,y.val)).val = EncodeSites.forward h.tieStrength (h.M c) (h.signs c) s t x y := by
  have htie :
      (tieAt h (c,x.val,y.val)).val =
        ((-h.tieStrength) • (1 : Matrix (Fin (h.m c)) (Fin (h.m c)) ℚ)) x y := by
    by_cases hxy : x = y
    · subst y
      simp [tieAt]
    · simp [tieAt, Matrix.one_apply_ne hxy, (Fin.val_ne_of_ne hxy)]
  obtain ⟨i,a⟩ := s
  obtain ⟨j,b⟩ := t
  cases i <;> cases a <;> cases j <;> cases b <;>
    simp only [forwardAt, signAt, EncodeSites.forward, e.signVal, QCode.val_ofRat,
      Matrix.zero_apply, htie]
  all_goals first
    | (rename_i i j
       by_cases hh : i = j <;> simp only [hh, ite_true, ite_false, Matrix.zero_apply, QCode.val_ofRat, htie])
    | (rename_i j
       cases h.signs c j <;> simp [e.mVal])

private def gramAt (j : Fin q) (row : Bool) (p : Diag) : QCode :=
  QCode.sumCodes (fun t r =>
    let x := if row then e.mCode (t.1,j.val,t.2,r) else e.mCode (t.1,j.val,r,t.2)
    QCode.mul x x) p (h.m p.1)

private theorem gramAtComp (j : Fin q) (row : Bool) : Computable (e.gramAt j row) := by
  have hf : Computable₂ (fun (t : Diag) r =>
      if row then e.mCode (t.1,j.val,t.2,r) else e.mCode (t.1,j.val,r,t.2)) := by
    cases row
    · exact Computable₂.mk (e.mComp.comp
        ((Computable.fst.comp Computable.fst).pair ((Computable.const j.val).pair
          (Computable.snd.pair (Computable.snd.comp Computable.fst)))))
    · exact Computable₂.mk (e.mComp.comp
        ((Computable.fst.comp Computable.fst).pair ((Computable.const j.val).pair
          ((Computable.snd.comp Computable.fst).pair Computable.snd))))
  change Computable (fun p : Diag × ℕ =>
    if row then e.mCode (p.1.1,j.val,p.1.2,p.2) else e.mCode (p.1.1,j.val,p.2,p.1.2)) at hf
  have hg : Computable₂ (fun (t : Diag) r =>
      let x := if row then e.mCode (t.1,j.val,t.2,r) else e.mCode (t.1,j.val,r,t.2)
      QCode.mul x x) := Computable₂.mk (QCode.mul_comp.comp hf hf)
  have hg := QCode.sumCodes_comp hg
  exact hg.comp Computable.id (h.mComputable.comp Computable.fst)

private theorem gramAtVal (c : Code) (j : Fin q) (row : Bool) (x : Fin (h.m c)) :
    (e.gramAt j row (c,x.val)).val =
      if row then (h.M c j * (h.M c j)ᵀ) x x else ((h.M c j)ᵀ * h.M c j) x x := by
  unfold gramAt
  rw [QCode.sumCodes_val, ← Fin.sum_univ_eq_sum_range]
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.mul_apply,
    transpose_apply, QCode.val_mul]
  all_goals exact Finset.sum_congr rfl fun i _ => by rw [e.mVal]


private def fieldAt (s : EncodeSites.Site (Fin q)) (p : Diag) : QCode :=
  match s with
  | (none,false) => QCode.add (e.uCode (p.1,p.2,p.2))
      (QCode.sumCodes (fun t j => if hj : j < q then
        if e.signAt ⟨j,hj⟩ t.1 then e.gramAt ⟨j,hj⟩ true t else
          negateCode (e.gramAt ⟨j,hj⟩ true t)
        else QCode.ofRat 0) p q)
  | (none,true) => QCode.ofRat 0
  | (some j,b) => if b = e.signAt j p.1 then negateCode (e.gramAt j false p) else QCode.ofRat 0

private theorem fieldAtComp (s : EncodeSites.Site (Fin q)) : Computable (e.fieldAt s) := by
  have hc (j : Fin q) : Computable (fun p : Diag =>
      if e.signAt j p.1 then e.gramAt j true p else negateCode (e.gramAt j true p)) :=
    (((e.signAtComp j).comp Computable.fst).cond (e.gramAtComp j true)
      (negateComp.comp (e.gramAtComp j true))).of_eq fun p => by cases e.signAt j p.1 <;> rfl
  have hs : Computable₂ (fun (t : Diag) (j : ℕ) => if hj : j < q then
        if e.signAt ⟨j,hj⟩ t.1 then e.gramAt ⟨j,hj⟩ true t else
          negateCode (e.gramAt ⟨j,hj⟩ true t)
        else QCode.ofRat 0) :=
    Computable₂.mk (boundedComp _ (fun j => (hc j).comp Computable.fst)
      Prod.snd Computable.snd _ (Computable.const _))
  have hsum := (QCode.sumCodes_comp hs).comp (Computable.id : Computable (@id Diag)) (Computable.const q)
  obtain ⟨j,b⟩ := s
  cases j with
  | none =>
    cases b
    · exact QCode.add_comp.comp (e.uComp.comp
        (Computable.fst.pair (Computable.snd.pair Computable.snd))) hsum
    · exact Computable.const _
  | some j =>
    exact chooseComp
      (Primrec.eq.decide.to_comp.comp (Computable.const b) ((e.signAtComp j).comp Computable.fst))
      (negateComp.comp (e.gramAtComp j false)) (Computable.const _)

private theorem fieldAtVal (c : Code) (s : EncodeSites.Site (Fin q)) (x : Fin (h.m c)) :
    (e.fieldAt s (c,x.val)).val = EncodeSites.field (h.U c) (h.M c) (h.signs c) s x x := by
  obtain ⟨j,b⟩ := s
  cases j with
  | none =>
    cases b
    · simp only [fieldAt, QCode.val_add, e.uVal, QCode.sumCodes_val, EncodeSites.field,
        Matrix.add_apply, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [j.isLt, dite_true, signAt, e.signVal]
      cases h.signs c j <;> simp [e.gramAtVal]
    · simp [fieldAt, EncodeSites.field]
  | some j =>
    simp only [fieldAt, EncodeSites.field, signAt, e.signVal]
    split <;> simp [*, e.gramAtVal]

private def couplingCode (p : Code × ℕ × ℕ × ℕ × ℕ) : QCode :=
  if hi : p.2.1 < siteCount q then
    if hj : p.2.2.1 < siteCount q then
      e.forwardAt ((EncodeSites.siteEquiv (Fin q)).symm ⟨p.2.1,hi⟩)
        ((EncodeSites.siteEquiv (Fin q)).symm ⟨p.2.2.1,hj⟩) (p.1,p.2.2.2)
    else QCode.ofRat 0
  else QCode.ofRat 0

set_option backward.isDefEq.respectTransparency false in
private theorem couplingCodeComp : Computable e.couplingCode := by
  let T := Code × ℕ × ℕ × ℕ × ℕ
  let base (i j : Fin (siteCount q)) (p : T) :=
    e.forwardAt ((EncodeSites.siteEquiv (Fin q)).symm i)
      ((EncodeSites.siteEquiv (Fin q)).symm j) (p.1,p.2.2.2)
  have hbase (i j : Fin (siteCount q)) : Computable (base i j) :=
    (e.forwardAtComp _ _).comp
      (Computable.fst.pair (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  let inner (i : Fin (siteCount q)) (p : T) :=
    if hj : p.2.2.1 < siteCount q then base i ⟨p.2.2.1,hj⟩ p else QCode.ofRat 0
  have hinner (i : Fin (siteCount q)) : Computable (inner i) :=
    boundedComp (base i) (hbase i) (fun p : T => p.2.2.1)
      (Computable.fst.comp (Computable.snd.comp Computable.snd)) _ (Computable.const _)
  exact boundedComp inner hinner (fun p : T => p.2.1) (Computable.fst.comp Computable.snd)
    _ (Computable.const _)

private theorem couplingCodeVal (c : Code) (i j : Fin (siteCount q)) (x y : Fin (h.m c)) :
    (e.couplingCode (c,i.val,j.val,x.val,y.val)).val = h.coupling c i j x y := by
  simp only [couplingCode, i.isLt, j.isLt, dite_true, Fin.eta]
  exact e.forwardAtVal c ((EncodeSites.siteEquiv (Fin q)).symm i) ((EncodeSites.siteEquiv (Fin q)).symm j) x y

private def fieldCode (p : Entry) : QCode :=
  if hi : p.2.1 < siteCount q then
    e.fieldAt ((EncodeSites.siteEquiv (Fin q)).symm ⟨p.2.1,hi⟩) (p.1,p.2.2)
  else QCode.ofRat 0

private theorem fieldCodeComp : Computable e.fieldCode :=
  boundedComp _ (fun _j => (e.fieldAtComp _).comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
     _ (Computable.fst.comp Computable.snd) _ (Computable.const _)

private theorem fieldCodeVal (c : Code) (i : Fin (siteCount q)) (x : Fin (h.m c)) :
    (e.fieldCode (c,i.val,x.val)).val = h.field c i x := by
  simp only [fieldCode, i.isLt, dite_true, Fin.eta]
  exact e.fieldAtVal c ((EncodeSites.siteEquiv (Fin q)).symm i) x

private def natCode (n : ℕ) : QCode := (n,0,0)

private theorem natCodeComp : Computable natCode :=
  Computable.id.pair ((Computable.const 0).pair (Computable.const 0))

@[simp] private theorem natCodeVal (n : ℕ) : (natCode n).val = (n : ℚ) := by
  simp [natCode, QCode.val]

private def siteOf (c : Code) (i : ℕ) : ℕ := i / h.m c
private def coordOf (c : Code) (i : ℕ) : ℕ := i % h.m c

private theorem siteOfComp : Computable₂ (siteOf (h := h)) :=
  Computable₂.mk (Primrec.nat_div.to_comp.comp Computable.snd (h.mComputable.comp Computable.fst))

private theorem coordOfComp : Computable₂ (coordOf (h := h)) :=
  Computable₂.mk (Primrec.nat_mod.to_comp.comp Computable.snd (h.mComputable.comp Computable.fst))

private def aEntry (p : Entry) : QCode :=
  if p.2.1 = p.2.2 then natCode (siteOf (h := h) p.1 p.2.1 + 1) else QCode.ofRat 0

private theorem aEntryComp : Computable (aEntry (h := h)) :=
  chooseComp (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd))
    (natCodeComp.comp (Primrec.nat_add.to_comp.comp
      (siteOfComp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.const 1))) (Computable.const _)

private def bEntry (p : Entry) : QCode :=
  let i := siteOf (h := h) p.1 p.2.1
  let j := siteOf (h := h) p.1 p.2.2
  let x := coordOf (h := h) p.1 p.2.1
  let y := coordOf (h := h) p.1 p.2.2
  if i < j then QCode.mul (natCode (j-i)) (e.couplingCode (p.1,i,j,x,y)) else
  if j < i then QCode.mul (natCode (i-j)) (e.couplingCode (p.1,j,i,y,x)) else QCode.ofRat 0

private theorem bEntryComp : Computable e.bEntry := by
  let f := fun p : Entry => p.1
  let l := fun p : Entry => p.2.1
  let r := fun p : Entry => p.2.2
  let i := fun p : Entry => siteOf (h := h) (f p) (l p)
  let j := fun p : Entry => siteOf (h := h) (f p) (r p)
  let x := fun p : Entry => coordOf (h := h) (f p) (l p)
  let y := fun p : Entry => coordOf (h := h) (f p) (r p)
  have hf : Computable f := Computable.fst
  have hl : Computable l := Computable.fst.comp Computable.snd
  have hr : Computable r := Computable.snd.comp Computable.snd
  have hi : Computable i := siteOfComp.comp hf hl
  have hj : Computable j := siteOfComp.comp hf hr
  have hx : Computable x := coordOfComp.comp hf hl
  have hy : Computable y := coordOfComp.comp hf hr
  have term {i j x y : Entry → ℕ} (hi : Computable i) (hj : Computable j)
      (hx : Computable x) (hy : Computable y) :
      Computable (fun p => QCode.mul (natCode (j p - i p)) (e.couplingCode (p.1,i p,j p,x p,y p))) :=
    QCode.mul_comp.comp (natCodeComp.comp (Primrec.nat_sub.to_comp.comp hj hi))
      (e.couplingCodeComp.comp (hf.pair (hi.pair (hj.pair (hx.pair hy)))))
  exact chooseComp (Primrec.nat_lt.decide.to_comp.comp hi hj) (term hi hj hx hy)
    (chooseComp (Primrec.nat_lt.decide.to_comp.comp hj hi) (term hj hi hy hx) (Computable.const _))

private def rEntry (p : Entry) : QCode :=
  if p.2.1 = p.2.2 then e.fieldCode
    (p.1,siteOf (h := h) p.1 p.2.1,coordOf (h := h) p.1 p.2.1) else QCode.ofRat 0

private theorem rEntryComp : Computable e.rEntry :=
  chooseComp (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd))
    (e.fieldCodeComp.comp (Computable.fst.pair
      ((siteOfComp.comp Computable.fst (Computable.fst.comp Computable.snd)).pair
        (coordOfComp.comp Computable.fst (Computable.fst.comp Computable.snd)))))
    (Computable.const _)

private theorem aEntryVal (c : Code) (i j : Fin (siteCount q * h.m c)) :
    (aEntry (h := h) (c,i.val,j.val)).val = (h.data c).A i j := by
  change _ = (EncodeBlocks.A (siteCount q) (h.m c)) i j
  by_cases hij : i = j
  · subst j
    simp [aEntry, EncodeBlocks.A, EncodeBlocks.level, siteOf]
  · have hn : i.val ≠ j.val := fun k => hij (Fin.ext k)
    simp [aEntry, EncodeBlocks.A, hij, hn]

private theorem bEntryVal (c : Code) (i j : Fin (siteCount q * h.m c)) :
    (e.bEntry (c,i.val,j.val)).val = (h.data c).B i j := by
  obtain ⟨⟨u,x⟩, rfl⟩ := (finProdFinEquiv (m := siteCount q) (n := h.m c)).surjective i
  obtain ⟨⟨v,y⟩, rfl⟩ := (finProdFinEquiv (m := siteCount q) (n := h.m c)).surjective j
  have hi : siteOf (h := h) c (finProdFinEquiv (u,x)).val = u.val :=
    congrArg (fun p : Fin (siteCount q) × Fin (h.m c) => p.1.val)
      (finProdFinEquiv.symm_apply_apply (u,x))
  have hj : siteOf (h := h) c (finProdFinEquiv (v,y)).val = v.val :=
    congrArg (fun p : Fin (siteCount q) × Fin (h.m c) => p.1.val)
      (finProdFinEquiv.symm_apply_apply (v,y))
  have hx : coordOf (h := h) c (finProdFinEquiv (u,x)).val = x.val :=
    congrArg (fun p : Fin (siteCount q) × Fin (h.m c) => p.2.val)
      (finProdFinEquiv.symm_apply_apply (u,x))
  have hy : coordOf (h := h) c (finProdFinEquiv (v,y)).val = y.val :=
    congrArg (fun p : Fin (siteCount q) × Fin (h.m c) => p.2.val)
      (finProdFinEquiv.symm_apply_apply (v,y))
  change _ = EncodeBlocks.B (h.coupling c) _ _
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [EncodeBlocks.B_upper _ _ _ _ _ huv]
    simp only [bEntry, hi, hj, hx, hy, show u.val < v.val from huv, ite_true, QCode.val_mul,
      natCodeVal, e.couplingCodeVal, Nat.cast_sub huv.le]
  · simp only [bEntry, hi, hj, lt_self_iff_false, ite_false, QCode.val_ofRat, EncodeBlocks.B_site]
  · rw [EncodeBlocks.B_lower _ _ _ _ _ hvu]
    simp only [bEntry, hi, hj, hx, hy, show ¬ u.val < v.val from (not_lt_of_ge hvu.le : ¬ u < v),
      ite_false, show v.val < u.val from hvu,
      ite_true, QCode.val_mul, natCodeVal, e.couplingCodeVal, Nat.cast_sub hvu.le]

private theorem rEntryVal (c : Code) (i j : Fin (siteCount q * h.m c)) :
    (e.rEntry (c,i.val,j.val)).val = (h.data c).R i j := by
  change _ = EncodeBlocks.R (h.field c) i j
  by_cases hij : i = j
  · subst j
    let x := finProdFinEquiv.symm i
    change (e.rEntry (c,i.val,i.val)).val = _
    simp only [rEntry, ite_true, EncodeBlocks.R, diagonal_apply_eq]
    exact e.fieldCodeVal c x.1 x.2
  · have hn : i.val ≠ j.val := fun k => hij (Fin.ext k)
    simp [rEntry, EncodeBlocks.R, hij, hn]

private def thresholdCode (c : Code) : QCode :=
  QCode.add (QCode.ofRat ((2 * (Fintype.card (Fin q) : ℚ) + 1) * h.tieStrength ^ 2))
    (negateCode (e.aCode c))

/-- The sparse-game data can be evaluated from the original entries alone. -/
def assembled : EffectiveData h.data where
  size_comp := h.mComputable
  a := aEntry (h := h)
  b := e.bEntry
  r := e.rEntry
  threshold := e.thresholdCode
  a_comp := aEntryComp
  b_comp := e.bEntryComp
  r_comp := e.rEntryComp
  threshold_comp := QCode.add_comp.comp (Computable.const _) (negateComp.comp e.aComp)
  a_val := aEntryVal
  b_val := e.bEntryVal
  r_val := e.rEntryVal
  threshold_val := by
    intro c
    simp [thresholdCode, QCode.val_add, e.aVal, EncodeSites.rationalBaseline, sub_eq_add_neg]

include e in
/-- Compute the input to the sparse reduction from the signed objectives and
the effective accessors for their coefficients. -/
theorem sparseGameInput : SparseGameInput :=
  SingleInput.sparseGameInput h e.assembled

end Effective
end SingleInput
end Capacity
