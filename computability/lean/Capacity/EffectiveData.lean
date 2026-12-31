import Capacity.Assembly
import Mathlib.Tactic.FinCases

/-! Effective rational data determine the comparison offset and the
row-major channel encoding. The finite coefficient alphabets let the encoder
return the exact canonical rational codes expected by `Channel.encode`. -/

noncomputable section

namespace Capacity

open Nat.Partrec (Code)

private theorem computable_ite {A B : Type*} [Primcodable A] [Primcodable B]
    {p : A → Prop} [DecidablePred p] {f g : A → B}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) := by
  refine (hp.cond hf hg).of_eq fun a => ?_
  by_cases h : p a <;> simp [h]

private theorem computable_tabulate {A B : Type*} [Primcodable A] [Primcodable B]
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

namespace QCode

/-- Addition of the first `n` terms, using unnormalized rational codes. -/
def sumCodes {A : Type*} (f : A → ℕ → QCode) (a : A) : ℕ → QCode
  | 0 => (0, 0, 0)
  | n + 1 => add (sumCodes f a n) (f a n)

theorem sumCodes_comp {A : Type*} [Primcodable A] {f : A → ℕ → QCode}
    (hf : Computable₂ f) : Computable₂ (sumCodes f) := by
  have step : Computable₂ (fun p : A × ℕ => fun s : ℕ × QCode =>
      add s.2 (f p.1 s.1)) :=
    Computable₂.mk (add_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (0, 0, 0)) step).of_eq fun p => ?_)
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => add x (f p.1 n)) ih

theorem sumCodes_val {A : Type*} (f : A → ℕ → QCode) (a : A) (n : ℕ) :
    (sumCodes f a n).val = ∑ j ∈ Finset.range n, (f a j).val := by
  induction n with
  | zero => simp [sumCodes, val]
  | succ n ih => rw [sumCodes, val_add, ih, Finset.sum_range_succ]

private def canonicalFrom (L : List ℚ) (q : QCode) : QCode :=
  match L with
  | [] => ofRat 0
  | a :: xs => if q.val = a then ofRat a else canonicalFrom xs q

private theorem eq_val_comp (a : ℚ) : Computable (fun q : QCode => decide (q.val = a)) := by
  have h₁ : Computable (fun q : QCode => decide (q.val < a)) := by
    simpa only [val_ofRat, id_eq] using (lt_comp.comp Computable.id (Computable.const (ofRat a)))
  have h₂ : Computable (fun q : QCode => decide (a < q.val)) := by
    simpa only [val_ofRat, id_eq] using (lt_comp.comp (Computable.const (ofRat a)) Computable.id)
  refine (Primrec.not.to_comp.comp (Primrec.or.to_comp.comp h₁ h₂)).of_eq fun q => ?_
  rcases lt_trichotomy q.val a with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne']

private theorem canonicalFrom_comp (L : List ℚ) : Computable (canonicalFrom L) := by
  induction L with
  | nil => exact Computable.const _
  | cons a xs ih => exact computable_ite (eq_val_comp a) (Computable.const _) ih

private theorem canonicalFrom_eq {L : List ℚ} {q : QCode} (h : q.val ∈ L) :
    canonicalFrom L q = ofRat q.val := by
  induction L with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : q.val = a
    · simp [canonicalFrom, ha]
    · exact (ite_eq_right ha).trans (ih ((List.mem_cons.mp h).resolve_left ha))

end QCode

/-- Effective access to the rational construction data. Natural indices may
have any padding outside the matrix dimensions. -/
structure EffectiveData {l : ℕ} (g : Code → Data l) where
  size_comp : Computable (fun c => (g c).m)
  a : Code × ℕ × ℕ → QCode
  b : Code × ℕ × ℕ → QCode
  r : Code × ℕ × ℕ → QCode
  threshold : Code → QCode
  a_comp : Computable a
  b_comp : Computable b
  r_comp : Computable r
  threshold_comp : Computable threshold
  a_val : ∀ c (i j : Fin (l * (g c).m)), (a (c,i.val,j.val)).val = (g c).A i j
  b_val : ∀ c (i j : Fin (l * (g c).m)), (b (c,i.val,j.val)).val = (g c).B i j
  r_val : ∀ c (i j : Fin (l * (g c).m)), (r (c,i.val,j.val)).val = (g c).R i j
  threshold_val : ∀ c, (threshold c).val = (g c).b

namespace EffectiveData

variable {l : ℕ} {g : Code → Data l} (e : EffectiveData g)

private theorem dim_comp (e : EffectiveData g) : Computable (fun c => l * (g c).m) :=
  Primrec.nat_mul.to_comp.comp (Computable.const l) e.size_comp

/-- Compute the offset with the same trace and normalization as in `Data.offset`. -/
theorem offset (e : EffectiveData g) : ∃ a : Code → QCode, Computable a ∧ ∀ c, (a c).val = (g c).offset := by
  let d (c : Code) (j : ℕ) := e.r (c,j,j)
  have hc : Computable₂ d :=
    Computable₂.mk (e.r_comp.comp (Computable.fst.pair (Computable.snd.pair Computable.snd)))
  let tr (c : Code) := QCode.sumCodes d c (l * (g c).m)
  have htr : Computable tr := (QCode.sumCodes_comp hc).comp Computable.id e.dim_comp
  let invSize (c : Code) : QCode := (1, 0, (g c).m - 1)
  have hinv : Computable invSize :=
    (Computable.const 1).pair ((Computable.const 0).pair (Computable.pred.comp e.size_comp))
  refine ⟨fun c => QCode.add (e.threshold c)
    (QCode.mul (QCode.ofRat (-1)) (QCode.mul (tr c) (invSize c))), ?_, ?_⟩
  · exact QCode.add_comp.comp e.threshold_comp
      (QCode.mul_comp.comp (Computable.const _) (QCode.mul_comp.comp htr hinv))
  · intro c
    have htrace : (tr c).val = (g c).R.trace := by
      rw [QCode.sumCodes_val, Matrix.trace, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => e.r_val c i i
    have hsize : (invSize c).val = 1 / ((g c).m : ℚ) := by
      simp only [invSize, QCode.val, Nat.cast_one, Nat.cast_zero, sub_zero, ← Nat.cast_add_one,
        Nat.sub_add_cancel (g c).positive]
    rw [QCode.val_add, e.threshold_val, QCode.val_mul, QCode.val_ofRat, QCode.val_mul,
      htrace, hsize, Data.offset]
    simp [div_eq_mul_inv, sub_eq_add_neg]

private abbrev Entry := Code × ℕ × ℕ × ℕ

private def identityEntry (t : Entry) : QCode :=
  if t.2.2.1 = t.2.2.2 then QCode.ofRat 1 else QCode.ofRat 0

private theorem identityEntry_comp : Computable identityEntry :=
  computable_ite (Primrec.eq.decide.to_comp.comp ((Computable.fst.comp Computable.snd).comp
    Computable.snd) (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (Computable.const _) (Computable.const _)

private def rawEntry (s ξ : ℚ) (t : Entry) : QCode :=
  let z := identityEntry t
  let i := (t.1,t.2.2.1,t.2.2.2)
  if t.2.1 = 0 then z else
  if t.2.1 = 1 then
    QCode.mul (QCode.ofRat (s^6)) (QCode.add z (QCode.mul (QCode.ofRat ξ) (e.a i))) else
  if t.2.1 = 2 then QCode.mul (QCode.ofRat (1 - 3*s^12/4)) z else
    QCode.add z (QCode.mul (QCode.ofRat (-(s^12/2) * ξ^2))
      (QCode.add (QCode.mul (QCode.ofRat s) (e.b i)) (QCode.mul (QCode.ofRat (s^2)) (e.r i))))

private theorem rawEntry_comp (s ξ : ℚ) : Computable (e.rawEntry s ξ) := by
  have hm : Computable (fun t : Entry => t.2.1) := Computable.fst.comp Computable.snd
  have test (j : ℕ) : Computable (fun t : Entry => decide (t.2.1 = j)) :=
    Primrec.eq.decide.to_comp.comp hm (Computable.const j)
  have indexes : Computable (fun t : Entry => (t.1,t.2.2)) :=
    Computable.fst.pair (Computable.snd.comp Computable.snd)
  apply computable_ite (test 0) identityEntry_comp
  apply computable_ite (test 1)
    (QCode.mul_comp.comp (Computable.const _) (QCode.add_comp.comp identityEntry_comp
      (QCode.mul_comp.comp (Computable.const _) (e.a_comp.comp indexes))))
  apply computable_ite (test 2) (QCode.mul_comp.comp (Computable.const _) identityEntry_comp)
  exact QCode.add_comp.comp identityEntry_comp
    (QCode.mul_comp.comp (Computable.const _) (QCode.add_comp.comp
      (QCode.mul_comp.comp (Computable.const _) (e.b_comp.comp indexes))
      (QCode.mul_comp.comp (Computable.const _) (e.r_comp.comp indexes))))

private theorem rawEntry_val (s ξ : ℚ) (c : Code) (a : Fin 4)
    (i j : Fin (l * (g c).m)) :
    (e.rawEntry s ξ (c,a.val,i.val,j.val)).val = ((g c).H s ξ).link a i j := by
  have hdiag : (identityEntry (c,a.val,i.val,j.val)).val =
      (1 : Matrix (Fin (l * (g c).m)) (Fin (l * (g c).m)) ℚ) i j := by
    simp only [identityEntry, Matrix.one_apply, Fin.ext_iff]
    split <;> simp
  fin_cases a <;> simp [rawEntry, hdiag, Channel.link, e.a_val, e.b_val, e.r_val]
  all_goals ring

private def alphabet (s ξ : ℚ) (aVals bVals rVals : Finset ℚ) : Finset ℚ :=
  {0, 1, 1 - 3*s^12/4} ∪
    (({0, 1} : Finset ℚ) ×ˢ aVals).image (fun t => s^6 * (t.1 + ξ * t.2)) ∪
    (({0, 1} : Finset ℚ) ×ˢ bVals ×ˢ rVals).image
      (fun t => t.1 - (s^12/2) * (ξ^2 * (s * t.2.1 + s^2 * t.2.2)))

private theorem mem_alphabet (s ξ : ℚ) {aVals bVals rVals : Finset ℚ} (c : Code)
    (a : Fin 4) (i j : Fin (l * (g c).m))
    (ha : (g c).A i j ∈ aVals) (hb : (g c).B i j ∈ bVals) (hr : (g c).R i j ∈ rVals) :
    ((g c).H s ξ).link a i j ∈ alphabet s ξ aVals bVals rVals := by
  let z := (1 : Matrix (Fin (l * (g c).m)) (Fin (l * (g c).m)) ℚ) i j
  have hz : z ∈ ({0, 1} : Finset ℚ) := by
    by_cases h : i = j <;> simp [z, Matrix.one_apply, h]
  fin_cases a
  · change z ∈ _
    by_cases h : i = j <;> simp [alphabet, z, Matrix.one_apply, h]
  · suffices s^6 * (z + ξ * (g c).A i j) ∈ alphabet s ξ aVals bVals rVals from this
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨(z, (g c).A i j), Finset.mem_product.mpr ⟨hz, ha⟩, rfl⟩
  · suffices (1 - 3*s^12/4) * z ∈ alphabet s ξ aVals bVals rVals from this
    by_cases h : i = j <;> simp [alphabet, z, Matrix.one_apply, h]
  · suffices z - (s^12/2) * (ξ^2 * (s * (g c).B i j + s^2 * (g c).R i j)) ∈
        alphabet s ξ aVals bVals rVals from this
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨(z, (g c).B i j, (g c).R i j),
      Finset.mem_product.mpr ⟨hz, Finset.mem_product.mpr ⟨hb, hr⟩⟩, rfl⟩

private theorem channel_encode_comp {H : Code → Channel} (hd : Computable (fun c => (H c).d))
    {entry : Entry → QCode} (hc : Computable entry)
    (he : ∀ c (a : Fin 4) (i j : Fin (H c).d),
      entry (c,a.val,i.val,j.val) = QCode.ofRat ((H c).link a i j)) :
    Computable (fun c => (H c).encode) := by
  let f (c : Code) (j : ℕ) :=
    let d := (H c).d
    let tail := j % (d*d)
    entry (c,j/(d*d),tail/d,tail%d)
  have hf : Computable₂ f := by
    have dim : Computable (fun t : Code × ℕ => (H t.1).d) := hd.comp Computable.fst
    have square : Computable (fun t : Code × ℕ => (H t.1).d * (H t.1).d) :=
      Primrec.nat_mul.to_comp.comp dim dim
    have tail : Computable (fun t : Code × ℕ => t.2 % ((H t.1).d * (H t.1).d)) :=
      Primrec.nat_mod.to_comp.comp Computable.snd square
    exact Computable₂.mk (hc.comp (Computable.fst.pair
      ((Primrec.nat_div.to_comp.comp Computable.snd square).pair
        ((Primrec.nat_div.to_comp.comp tail dim).pair (Primrec.nat_mod.to_comp.comp tail dim)))))
  have hn : Computable (fun c => 4 * ((H c).d * (H c).d)) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) (Primrec.nat_mul.to_comp.comp hd hd)
  refine (hd.pair (computable_tabulate hn hf)).of_eq fun c => ?_
  unfold Channel.encode
  congr 1
  apply congrArg List.ofFn
  funext j
  let k := (Input.entryIndex (H c).d).symm j
  exact he c k.1 k.2.1 k.2.2

/-- For fixed scales and entry alphabets, the exact row-major canonical
channel encoding is computable. -/
theorem encode (e : EffectiveData g) (s ξ : ℚ) {aVals bVals rVals : Finset ℚ}
    (ha : ∀ c i j, (g c).A i j ∈ aVals) (hb : ∀ c i j, (g c).B i j ∈ bVals)
    (hr : ∀ c i j, (g c).R i j ∈ rVals) :
    Computable (fun c => ((g c).H s ξ).encode) := by
  let L := (alphabet s ξ aVals bVals rVals).toList
  apply channel_encode_comp e.dim_comp ((QCode.canonicalFrom_comp L).comp (e.rawEntry_comp s ξ))
  intro c a i j
  change Fin (l * (g c).m) at i j
  change QCode.canonicalFrom L (e.rawEntry s ξ (c,a.val,i.val,j.val)) = _
  have hentry := e.rawEntry_val s ξ c a i j
  have hm : (e.rawEntry s ξ (c,a.val,i.val,j.val)).val ∈ L :=
    hentry.symm ▸ Finset.mem_toList.mpr
      (mem_alphabet s ξ c a i j (ha c i j) (hb c i j) (hr c i j))
  exact (QCode.canonicalFrom_eq hm).trans (congrArg QCode.ofRat hentry)

/-- The channel-encoding hypothesis in `SparseGames` follows from its
entrywise sparsity promise and effective access to its data. -/
theorem encode_of_sparse (e : EffectiveData g) {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ} {w : ℕ}
    (hs : ∀ c, Promise.Construction levels bVals rVals w (g c)) :
    ∀ s : ℚ, 0 < s → s ≤ 1 → Computable (fun c => ((g c).H s (Promise.xi l)).encode) := by
  intro s _ _
  let aVals : Finset ℚ := insert 0 (Finset.univ.image (fun i : Fin l => (i.val : ℚ) + 1))
  refine e.encode s (Promise.xi l) (aVals := aVals) ?_
    (fun c => (hs c).b_entries) (fun c => (hs c).r_entries)
  intro c i j
  rw [(hs c).a_eq]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.mem_insert_self _ _

/-- Assemble the sparse game hypotheses with the two computability fields
proved from effective finite data. -/
theorem sparseGames (e : EffectiveData g) {Δ : ℚ} {w : ℕ}
    {levels : ∀ d : ℕ, Fin d → Fin l} {bVals rVals : Finset ℚ}
    (dim : 0 < l) (parity : Even l) (gap : 0 < Δ)
    (game : ∀ c, (g c).Game c Δ)
    (sparse : ∀ c, Promise.Construction levels bVals rVals w (g c))
    (comm : ∀ c, (g c).B = (g c).K * (g c).A - (g c).A * (g c).K)
    (skew : ∀ c, (g c).K.transpose = -(g c).K)
    (distinct : ∀ c i j, Uniform.levelsQ levels (l*(g c).m) i =
      Uniform.levelsQ levels (l*(g c).m) j → (g c).K i j = 0) :
    SparseGames l g Δ levels bVals rVals w :=
  ⟨dim, parity, gap, game, sparse, comm, skew, distinct, e.offset, e.encode_of_sparse sparse⟩

end EffectiveData
end Capacity
