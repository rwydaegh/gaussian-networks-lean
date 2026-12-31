import Capacity.LengthMat

/-! Uniform rational determinant evaluation by expanding along the first row. -/

noncomputable section
namespace Capacity.LengthGrid
open Matrix

private abbrev Columns := List ℕ
private abbrev MinorTable := List (Columns × QCode)
private abbrev zeroCode : QCode := (0, 0, 0)
private abbrev oneCode : QCode := (1, 0, 0)

private theorem tabulate_comp {A B : Type} [Primcodable A] [Primcodable B]
    {n : A → ℕ} {f : A → ℕ → B} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => List.ofFn fun i : Fin (n a) => f a i.val) := by
  have step : Computable₂ (fun a : A => fun b : ℕ × List B => b.2 ++ [f a b.1]) :=
    Computable₂.mk (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec hn (Computable.const []) step).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun l : List B => l ++ [f a k]) ih

private theorem listMap_comp {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {l : A → List B} {f : A → B → C} (hl : Computable l) (hf : Computable₂ f)
    (b : B) : Computable (fun a => (l a).map (f a)) := by
  have h : Computable₂ (fun a k => f a ((l a).getD k b)) :=
    (hf.comp Computable.fst ((Primrec.list_getD b).to_comp.comp
      (hl.comp Computable.fst) Computable.snd)).to₂
  refine (tabulate_comp (Computable.list_length.comp hl) h).of_eq fun a => ?_
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD_eq_getElem?_getD]

private def signCode (j : ℕ) : QCode := bif Nat.bodd j then (0, 1, 0) else oneCode

private theorem signCode_comp : Computable signCode :=
  Computable.nat_bodd.cond (Computable.const _) (Computable.const _)

private theorem signCode_val (j : ℕ) : ((signCode j).val : ℝ) = (-1) ^ j := by
  induction j with
  | zero => norm_num [signCode, QCode.val]
  | succ j ih =>
    rw [pow_succ, ← ih]
    cases h : Nat.bodd j <;> norm_num [signCode, Nat.bodd_succ, h, QCode.val]

private def lookupMinor (T : MinorTable) (c : Columns) : QCode :=
  (T.getD (T.findIdx (fun e => decide (c = e.1))) ([], zeroCode)).2

private theorem lookupMinor_comp : Computable₂ lookupMinor := by
  have hp : Primrec₂ (fun c : MinorTable × Columns => fun e : Columns × QCode =>
      decide (c.2 = e.1)) :=
    (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂
  have hi : Primrec (fun p : MinorTable × Columns => p.1.findIdx (fun e => decide (p.2 = e.1))) :=
    Primrec.list_findIdx Primrec.fst hp
  have ht : Primrec (fun p : MinorTable × Columns =>
      p.1.getD (p.1.findIdx (fun e => decide (p.2 = e.1))) ([], zeroCode)) :=
    (Primrec.list_getD ([], zeroCode)).comp Primrec.fst hi
  exact (Primrec.snd.comp ht).to_comp

private theorem lookupMinor_val {T : MinorTable} {c : Columns} {v : ℝ}
    (hex : ∃ q, (c, q) ∈ T)
    (hval : ∀ q, (c, q) ∈ T → (q.val : ℝ) = v) :
    ((lookupMinor T c).val : ℝ) = v := by
  let p : Columns × QCode → Bool := fun e => decide (c = e.1)
  obtain ⟨q, hq⟩ := hex
  have hj : T.findIdx p < T.length :=
    List.findIdx_lt_length_of_exists ⟨(c,q), hq, by simp [p]⟩
  have hc : c = T[T.findIdx p].1 := by
    simpa [p] using (List.findIdx_getElem (xs := T) (p := p) (w := hj))
  have hm := List.getElem_mem hj
  change ((T.getD (T.findIdx p) ([], zeroCode)).2.val : ℝ) = v
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  apply hval
  rw [hc]
  exact hm

private def extendCols (N : ℕ) (T : MinorTable) : List Columns :=
  (List.range N).flatMap fun j => T.map fun e => j :: e.1

private theorem extendCols_comp : Computable₂ extendCols := by
  apply Primrec₂.to_comp
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
  exact (Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).to₂).to₂

private theorem eraseIdx_comp : Computable₂ (@List.eraseIdx ℕ) := by
  apply Primrec₂.to_comp
  apply (Primrec.list_append.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).of_eq
  intro p
  exact (List.eraseIdx_eq_take_drop_succ _ _).symm

private def expandTerm {A : Type} (e : A × ℕ × ℕ → QCode)
    (p : A × ℕ × MinorTable × Columns) (j : ℕ) : QCode :=
  QCode.mul (QCode.mul (signCode j) (e (p.1, p.2.1, p.2.2.2.getD j 0)))
    (lookupMinor p.2.2.1 (p.2.2.2.eraseIdx j))

private theorem expandTerm_comp {A : Type} [Primcodable A] {e : A × ℕ × ℕ → QCode}
    (he : Computable e) : Computable₂ (expandTerm e) := by
  have hc : Computable (fun p : (A × ℕ × MinorTable × Columns) × ℕ => p.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have he' : Computable (fun p : (A × ℕ × MinorTable × Columns) × ℕ =>
      e (p.1.1, p.1.2.1, p.1.2.2.2.getD p.2 0)) :=
    he.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
        ((Primrec.list_getD 0).to_comp.comp hc Computable.snd)))
  exact QCode.mul_comp.comp
    (QCode.mul_comp.comp (signCode_comp.comp Computable.snd) he')
    (lookupMinor_comp.comp (Computable.fst.comp (Computable.snd.comp
      (Computable.snd.comp Computable.fst))) (eraseIdx_comp.comp hc Computable.snd))

private def minorStep {A : Type} (e : A × ℕ × ℕ → QCode) (p : A × ℕ)
    (s : ℕ × MinorTable) : MinorTable :=
  (extendCols p.2 s.2).map fun c =>
    (c, sumCode (expandTerm e) (p.1, p.2 - (s.1 + 1), s.2, c) (s.1 + 1))

private theorem minorStep_comp {A : Type} [Primcodable A] {e : A × ℕ × ℕ → QCode}
    (he : Computable e) : Computable₂ (minorStep e) := by
  apply Computable₂.mk
  have hn : Computable (fun p : (A × ℕ) × (ℕ × MinorTable) => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hk : Computable (fun p : (A × ℕ) × (ℕ × MinorTable) => p.2.1 + 1) :=
    Computable.succ.comp (Computable.fst.comp Computable.snd)
  have ht : Computable (fun p : (A × ℕ) × (ℕ × MinorTable) => p.2.2) :=
    Computable.snd.comp Computable.snd
  refine listMap_comp (extendCols_comp.comp hn ht) ?_ []
  exact Computable₂.mk (Computable.snd.pair ((sumCode_comp (expandTerm_comp he)).comp
    ((((Computable.fst.comp Computable.fst).comp Computable.fst).pair
      ((Primrec.nat_sub.to_comp.comp (hn.comp Computable.fst)
        (hk.comp Computable.fst)).pair ((ht.comp Computable.fst).pair Computable.snd))))
    (hk.comp Computable.fst)))

private def minorTable {A : Type} (e : A × ℕ × ℕ → QCode) (a : A) (N : ℕ) : ℕ → MinorTable
  | 0 => [([], oneCode)]
  | k + 1 => minorStep e (a, N) (k, minorTable e a N k)

private theorem minorTable_comp {A : Type} [Primcodable A] {e : A × ℕ × ℕ → QCode}
    (he : Computable e) : Computable (fun p : (A × ℕ) × ℕ => minorTable e p.1.1 p.1.2 p.2) := by
  have step : Computable₂ (fun p : (A × ℕ) × ℕ => fun s : ℕ × MinorTable =>
      minorStep e p.1 s) :=
    Computable₂.mk ((minorStep_comp he).comp (Computable.fst.comp Computable.fst) Computable.snd)
  refine (Computable.nat_rec Computable.snd (Computable.const [([], oneCode)]) step).of_eq
    fun p => ?_
  induction p.2 with
  | zero => rfl
  | succ k ih => exact congrArg (fun t => minorStep e p.1 (k, t)) ih

/-- For a column list of length `k`, use the bottom `k` rows of the given entries. -/
private def bottomMinor {A : Type} (e : A × ℕ × ℕ → QCode) (a : A)
    (N k : ℕ) (c : Columns) : Mat k :=
  Matrix.of fun i j => ((e (a, N - k + i.val, c.getD j.val 0)).val : ℝ)

private theorem eraseIdx_getD {c : Columns} {k : ℕ} (hc : c.length = k + 1)
    (j : Fin (k + 1)) (l : Fin k) :
    (c.eraseIdx j.val).getD l.val 0 = c.getD (j.succAbove l).val 0 := by
  have hj : j.val < c.length := by simpa [hc] using j.isLt
  have hl : l.val < (c.eraseIdx j.val).length := by
    simp [List.length_eraseIdx_of_lt hj, hc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  by_cases h : l.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, List.getElem_eraseIdx_of_lt hl h]
    rw [List.getElem?_eq_getElem (by simp [hc]), Option.getD_some]
    rfl
  · have h' : j.val ≤ l.val := Nat.le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h', List.getElem_eraseIdx_of_ge hl h']
    rw [List.getElem?_eq_getElem (by simp [hc]), Option.getD_some]
    rfl

private theorem bottomMinor_submatrix {A : Type} (e : A × ℕ × ℕ → QCode) (a : A)
    {N k : ℕ} (hk : k + 1 ≤ N) {c : Columns} (hc : c.length = k + 1) (j : Fin (k + 1)) :
    (bottomMinor e a N (k + 1) c).submatrix Fin.succ j.succAbove =
      bottomMinor e a N k (c.eraseIdx j.val) := by
  ext i l
  simp only [Matrix.submatrix_apply, bottomMinor, Matrix.of_apply, Fin.val_succ, eraseIdx_getD hc]
  rw [show N - (k + 1) + (i.val + 1) = N - k + i.val by omega]

private theorem minorTable_correct {A : Type} (e : A × ℕ × ℕ → QCode) (a : A) (N k : ℕ)
    (hk : k ≤ N) (c : Columns) (hc : c.length = k) (hb : ∀ j ∈ c, j < N) :
    (∃ q, (c,q) ∈ minorTable e a N k) ∧
      (∀ q, (c,q) ∈ minorTable e a N k → (q.val : ℝ) = (bottomMinor e a N k c).det) := by
  induction k generalizing c with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp hc
    subst c
    simp [minorTable, Matrix.det_fin_zero, QCode.val]
  | succ k ih =>
    let T := minorTable e a N k
    have hmem : c ∈ extendCols N T := by
      cases c with
      | nil => simp at hc
      | cons j ds =>
        have hj := hb j (by simp)
        have hd : ds.length = k := by simpa using hc
        obtain ⟨q, hq⟩ := (ih (by omega) ds hd (fun v hv => hb v (by simp [hv]))).1
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_map.mpr ⟨(ds,q), hq, rfl⟩⟩
    let out := fun b : Columns => sumCode (expandTerm e) (a, N - (k + 1), T, b) (k + 1)
    change (∃ q, (c,q) ∈ (extendCols N T).map (fun b => (b, out b))) ∧
      (∀ q, (c,q) ∈ (extendCols N T).map (fun b => (b, out b)) →
        (q.val : ℝ) = (bottomMinor e a N (k + 1) c).det)
    refine ⟨⟨out c, List.mem_map.mpr ⟨c, hmem, rfl⟩⟩, ?_⟩
    intro q hq
    obtain ⟨b, _, hbc⟩ := List.mem_map.mp hq
    obtain ⟨hb', hq'⟩ := Prod.mk.inj hbc
    subst b
    subst q
    dsimp [out]
    rw [sumCode_val, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    have hj : j.val < c.length := by simpa [hc] using j.isLt
    have hl : (c.eraseIdx j.val).length = k := by simp [List.length_eraseIdx_of_lt hj, hc]
    obtain ⟨hex, hval⟩ := ih (by omega) (c.eraseIdx j.val) hl
      (fun v hv => hb v (List.eraseIdx_subset hv))
    rw [bottomMinor_submatrix e a hk hc j]
    simp only [expandTerm, QCode.val_mul, Rat.cast_mul, signCode_val, bottomMinor,
      Matrix.of_apply, Fin.val_zero, Nat.add_zero]
    rw [lookupMinor_val hex hval]
    rfl

/-- The determinant of a uniformly rational matrix is computable as a rational code,
including when the dimension is part of the input. -/
theorem MatrixComputable.det {A : Type} [Primcodable A] {n : A → ℕ}
    {M : ∀ a, Mat (n a)} (hM : MatrixComputable M) (hn : Computable n) :
    ∃ f : A → QCode, Computable f ∧ ∀ a, ((f a).val : ℝ) = (M a).det := by
  obtain ⟨e, he, hv⟩ := hM
  refine ⟨fun a => lookupMinor (minorTable e a (n a) (n a)) (List.range (n a)), ?_, ?_⟩
  · exact lookupMinor_comp.comp ((minorTable_comp he).comp
      ((Computable.id.pair hn).pair hn)) (Primrec.list_range.to_comp.comp hn)
  · intro a
    obtain ⟨hex, hval⟩ := minorTable_correct e a (n a) (n a) le_rfl _ List.length_range
      (fun j hj => List.mem_range.mp hj)
    rw [lookupMinor_val hex hval]
    congr 1
    ext i j
    simp only [bottomMinor, Matrix.of_apply, Nat.sub_self, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_range j.isLt, Option.getD_some]
    exact hv a i j

end Capacity.LengthGrid
