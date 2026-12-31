import Networks.Digits
import Mathlib.Computability.Reduce
import Mathlib.Computability.TuringDegree

/-!
For any positive computable rational weights decreasing by a factor of at
least four, the weighted sum of a c.e. set is left-c.e. Its real Turing
degree, defined by access to fast Cauchy names, is the degree of the set.
-/

noncomputable section

namespace Networks

open Capacity Filter
open Nat.Partrec (Code)
open scoped Classical Computability

/-- A computable increasing sequence of rational lower bounds with supremum x. -/
def LeftCE (x : ℝ) : Prop :=
  ∃ q : ℕ → QCode, Computable q ∧ Monotone (fun k => ((q k).val : ℝ)) ∧
    IsLUB (Set.range fun k => ((q k).val : ℝ)) x

theorem halts_re : REPred Halts :=
  (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re

/-- The input-zero convention for Halts gives a many-one complete c.e. set. -/
theorem halts_complete {P : ℕ → Prop} (hP : REPred P) : P ≤₀ Halts := by
  let f (n : ℕ) := Part.assert (P n) (fun _ => Part.some ())
  have hf : Partrec f := hP
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (hf.map (Computable.const (0 : ℕ)).to₂))
  refine ⟨fun n => Encodable.encode (c.comp (Code.const n)),
    Primrec.encode.to_comp.comp
      (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const).to_comp, ?_⟩
  intro n
  simp [Halts, Code.eval, Code.eval_const, hc, f, Part.assert]

namespace Degree

variable {w : ℕ → QCode} {P : ℕ → Prop}

/-- Sum all marked terms before k. The auxiliary argument b may depend on k. -/
def partialCode (w : ℕ → QCode) (b : ℕ → Bool) (k : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (0, 0, 0)
    (fun i s => cond (b i) (QCode.add s (w i)) s) k

theorem partialCode_val (w : ℕ → QCode) (b : ℕ → Bool) (k : ℕ) :
    ((partialCode w b k).val : ℝ) = ∑ i ∈ Finset.range k, digit w (fun j => b j) i := by
  induction k with
  | zero => simp [partialCode, QCode.val]
  | succ k ih =>
    change ((cond (b k) (QCode.add (partialCode w b k) (w k)) (partialCode w b k)).val : ℝ) = _
    rw [Finset.sum_range_succ, ← ih]
    cases h : b k <;> simp [digit, h]

def seen (f : ℕ → ℕ) (k i : ℕ) : Bool :=
  (Code.evaln k (Denumerable.ofNat Code (f i)) 0).isSome

theorem seen_comp {f : ℕ → ℕ} (hf : Computable f) : Computable₂ (seen f) :=
  Primrec.option_isSome.to_comp.comp (Code.primrec_evaln.to_comp.comp
    ((Computable.fst.pair ((Computable.ofNat Code).comp (hf.comp Computable.snd))).pair
      (Computable.const 0)))

theorem seen_mono {f : ℕ → ℕ} {k l i : ℕ} (h : k ≤ l) (hk : seen f k i) :
    seen f l i := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
  exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono h hx⟩

theorem seen_iff (f : ℕ → ℕ) (i : ℕ) : Halts (f i) ↔ ∃ k, seen f k i := by
  simp only [Halts, Part.dom_iff_mem, Code.evaln_complete, seen, Option.isSome_iff_exists,
    Option.mem_def]
  exact exists_comm

theorem stage_comp {f : ℕ → ℕ} (hw : Computable w) (hf : Computable f) :
    Computable (fun k => partialCode w (seen f k) k) := by
  exact Computable.nat_rec (h := fun k (p : ℕ × QCode) =>
    cond (seen f k p.1) (QCode.add p.2 (w p.1)) p.2)
    Computable.id (Computable.const (0, 0, 0))
    (Computable.cond ((seen_comp hf).comp Computable.fst (Computable.fst.comp Computable.snd))
      (QCode.add_comp.comp (Computable.snd.comp Computable.snd)
        (hw.comp (Computable.fst.comp Computable.snd))) (Computable.snd.comp Computable.snd)).to₂

theorem prefix_le (hp : ∀ i, 0 < (w i).val) {P Q : ℕ → Prop} {k l : ℕ} (hkl : k ≤ l)
    (hPQ : ∀ i ∈ Finset.range k, P i → Q i) :
    ∑ i ∈ Finset.range k, digit w P i ≤ ∑ i ∈ Finset.range l, digit w Q i := by
  refine le_trans (Finset.sum_le_sum (g := digit w Q) ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl)
      (fun i _ _ => digit_nonneg hp Q i))
  intro i hi
  by_cases h : P i
  · simp [digit, h, hPQ i hi h]
  · simpa [digit, h] using digit_nonneg hp Q i

end Degree

open Degree

variable {w : ℕ → QCode} {P : ℕ → Prop}

/-- At stage k, simulate the first k programs with evaluation bound k.
The convergence proof does not assume a computable time bound for success. -/
theorem digitSum_leftCE (hw : Computable w) (hp : ∀ n, 0 < (w n).val)
    (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4) (hP : REPred P) :
    LeftCE (digitSum w P) := by
  obtain ⟨f, hf, he⟩ := halts_complete hP
  have he' : ∀ i, P i ↔ ∃ k, seen f k i := fun i => (he i).trans (seen_iff f i)
  refine ⟨_, stage_comp hw hf, ?_, ?_, ?_⟩
  · intro k l hkl
    simp only [partialCode_val]
    exact prefix_le hp hkl fun _ _ => seen_mono hkl
  · rintro _ ⟨k, rfl⟩
    simp only [partialCode_val]
    exact (prefix_le (Q := P) hp (le_refl k) (fun i _ hi => (he' i).mpr ⟨k, hi⟩)).trans
      ((digit_summable hp hs P).sum_le_tsum _ (fun i _ => digit_nonneg hp P i))
  · intro x hx
    apply le_of_tendsto (digit_summable hp hs P).hasSum.tendsto_sum_nat
    refine Eventually.of_forall fun n => ?_
    have h : ∀ᶠ k in atTop, ∀ i ∈ Finset.range n, P i → seen f k i := by
      refine (eventually_all_finset _).mpr fun i _ => ?_
      by_cases hi : P i
      · obtain ⟨m, hm⟩ := (he' i).mp hi
        exact (eventually_ge_atTop m).mono fun _ h _ => seen_mono h hm
      · exact Eventually.of_forall fun _ h => (hi h).elim
    obtain ⟨k, hkn, hk⟩ := ((eventually_ge_atTop n).and h).exists
    refine (prefix_le hp hkn hk).trans ?_
    simpa only [partialCode_val] using hx (Set.mem_range_self k)

theorem haltingSum_leftCE (hw : Computable w) (hp : ∀ n, 0 < (w n).val)
    (hs : ∀ n, (w (n+1)).val ≤ (w n).val / 4) : LeftCE (digitSum w Halts) :=
  digitSum_leftCE hw hp hs halts_re

/-- A concrete sequence with weights 4^(-n-1). -/
def quarterWeights (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (1, 0, 3) (fun _ s => QCode.mul s (1, 0, 3)) n

theorem quarterWeights_comp : Computable quarterWeights :=
  Computable.nat_rec (h := fun _ p => QCode.mul p.2 (1, 0, 3))
    Computable.id (Computable.const (1, 0, 3))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (1, 0, 3))).to₂

theorem quarterWeights_step (n : ℕ) : (quarterWeights (n+1)).val = (quarterWeights n).val / 4 := by
  change (QCode.mul (quarterWeights n) (1, 0, 3)).val = _
  rw [QCode.val_mul, show QCode.val (1, 0, 3) = 1/4 by norm_num [QCode.val]]
  ring

theorem quarterWeights_pos (n : ℕ) : 0 < (quarterWeights n).val := by
  induction n with
  | zero => norm_num [quarterWeights, QCode.val]
  | succ n ih => rw [quarterWeights_step]; positivity

theorem quarterWeights_sep (n : ℕ) :
    (quarterWeights (n+1)).val ≤ (quarterWeights n).val / 4 :=
  (quarterWeights_step n).le

theorem quarterSum_leftCE_noncomputable :
    LeftCE (digitSum quarterWeights Halts) ∧ ¬ IsComputableReal (digitSum quarterWeights Halts) :=
  ⟨haltingSum_leftCE quarterWeights_comp quarterWeights_pos quarterWeights_sep,
    haltingSum_not_computable quarterWeights_comp quarterWeights_pos quarterWeights_sep⟩

/-- A fast rational Cauchy name computable from a set of oracles. -/
def IsComputableRealIn (O : Set (ℕ →. ℕ)) (x : ℝ) : Prop :=
  ∃ q : ℕ → QCode, ComputableIn O q ∧ ∀ n, |((q n).val : ℝ) - x| ≤ (1/2 : ℝ)^n

namespace Degree

section OracleClosure

open Encodable Part

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
  {O : Set (ℕ →. ℕ)}

/- The closure rules below use Mathlib's inductive definition of relative
recursion. They carry the same oracle set through each step. -/

theorem pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => (f a, g a) := by
  unfold ComputableIn RecursiveIn at *
  exact (hf.pair hg).of_eq fun n => by cases decode (α := α) n <;> simp [Seq.seq]

theorem comp {f : β → γ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => f (g a) := by
  unfold ComputableIn RecursiveIn at *
  refine (hf.comp hg).of_eq fun n => ?_
  cases decode (α := α) n <;> simp [encodek]

theorem comp₂ {δ : Type*} [Primcodable δ] {f : β → γ → δ} {g : α → β} {h : α → γ} (hf : Computable₂ f)
    (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O fun a => f (g a) (h a) :=
  comp (Computable.computableIn hf) (pair hg hh)

theorem congr {f g : α → β} (hf : ComputableIn O f) (he : ∀ a, f a = g a) :
    ComputableIn O g := (funext he : f = g) ▸ hf

theorem branch {c : α → Bool} {f g : α → β}
    (hc : ComputableIn O c) (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => cond (c a) (f a) (g a) :=
  comp (Computable.cond Computable.fst (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd)).computableIn (pair hc (pair hf hg))

theorem recNat (z : β) {h : ℕ × β → β} (hh : ComputableIn O h) :
    ComputableIn O fun n : ℕ => Nat.rec (motive := fun _ => β) z
      (fun i s => h (i,s)) n := by
  have hz : ComputableIn O (fun _ : ℕ => z) := .const _
  have hx : ComputableIn O (fun p : ℕ × (ℕ × β) => h p.2) := comp hh .snd
  have hi : Nat.RecursiveIn O Part.some := Nat.Partrec.some.recursiveIn
  have hzero : Nat.RecursiveIn O (fun _ => Part.some 0) := .zero
  unfold ComputableIn RecursiveIn at hz hx ⊢
  refine ((hz.prec hx).comp (hzero.pair hi)).of_eq fun n => ?_
  simp [Seq.seq]
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

end OracleClosure

variable {O : Set (ℕ →. ℕ)} {q : ℕ → QCode}

theorem oracleTest (hw : Computable w) (hq : ComputableIn O q) :
    ComputableIn O (fun p : ℕ × QCode => Decoder.test w q p.1 p.2) := by
  have hw' : Computable (fun p : ℕ × QCode => w p.1) := hw.comp Computable.fst
  have ht := (QCode.add_comp.comp Computable.snd
    (QCode.mul_comp.comp (Computable.const (2, 0, 2)) hw')).computableIn (O := O)
  have hs := comp hq (Decoder.precision_comp.comp hw').computableIn
  have hc := comp₂ QCode.lt_comp ht hs
  exact Degree.congr hc (fun _ => rfl)

theorem oracleSubtotal (hw : Computable w) (hq : ComputableIn O q) :
    ComputableIn O (Decoder.subtotal w q) :=
  recNat (h := Decoder.step w q) (0, 0, 0) (branch (oracleTest hw hq)
    (QCode.add_comp.comp Computable.snd (hw.comp Computable.fst)).computableIn .snd)

def bits (P : ℕ → Prop) (i : ℕ) : Bool := decide (P i)

theorem bits_of_name (hw : Computable w) (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) (hx : IsComputableRealIn O (digitSum w P)) :
    ComputableIn O (bits P) := by
  obtain ⟨q, hq, ha⟩ := hx
  have ht := comp (oracleTest hw hq) (pair .id (oracleSubtotal hw hq))
  refine Degree.congr ht ?_
  intro i
  exact Bool.eq_iff_iff.mpr ((Decoder.test_correct hp hs ha i _
    (Decoder.subtotal_correct hp hs ha i)).trans (Bool.decide_iff (P i)).symm)

theorem oraclePartial (hw : Computable w) (hb : ComputableIn O (bits P)) :
    ComputableIn O (partialCode w (bits P)) :=
  recNat (h := fun p => cond (bits P p.1) (QCode.add p.2 (w p.1)) p.2)
    (0, 0, 0) (branch (comp hb .fst)
      (QCode.add_comp.comp Computable.snd (hw.comp Computable.fst)).computableIn .snd)

/-- The starting offset depends only on the fixed sequence of weights. -/
theorem offset (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) :
    ∃ m, ∀ n : ℕ, ((w (m+n)).val : ℝ) / 3 ≤ (1/2 : ℝ)^n := by
  have ht := (digit_summable hp hs (fun _ => True)).tendsto_atTop_zero
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have h0 : ((w m).val : ℝ) < 1 := by simpa [digit] using hm
  refine ⟨m, ?_⟩
  intro n
  induction n with
  | zero => rw [pow_zero]; simp only [Nat.add_zero]; linarith
  | succ n ih =>
    have h : ((w (m+n+1)).val : ℝ) ≤ (w (m+n)).val / 4 := by exact_mod_cast hs (m+n)
    have h' : (0 : ℝ) < (w (m+n)).val := by exact_mod_cast hp (m+n)
    rw [← Nat.add_assoc, pow_succ]
    linarith

theorem name_of_bits (hw : Computable w) (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) (hb : ComputableIn O (bits P)) :
    IsComputableRealIn O (digitSum w P) := by
  obtain ⟨m, hm⟩ := offset hp hs
  have hc : Computable (fun n => m+n+1) :=
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const m) Primrec.id)).to_comp
  refine ⟨_, comp (oraclePartial hw hb) hc.computableIn, ?_⟩
  intro n
  rw [partialCode_val, show (fun j => (bits P j : Prop)) = P by funext j; simp [bits],
    Finset.sum_range_succ, digitSum_split hp hs P (m+n)]
  have hn : 0 ≤ ∑' i, digit w P (i + (m+n+1)) :=
    tsum_nonneg fun _ => digit_nonneg hp P _
  rw [show ∀ x y : ℝ, x - (x + y) = -y by intros; ring, abs_neg, abs_of_nonneg hn]
  exact (digit_tail_le hp hs P (m+n)).trans (hm n)

end Degree

/-- Encode a total function as a numeric oracle using its standard output code. -/
def totalOracle {α : Type*} [Primcodable α] (f : ℕ → α) : ℕ →. ℕ :=
  fun i => Part.some (Encodable.encode (f i))

def setOracle (P : ℕ → Prop) : ℕ →. ℕ := totalOracle (bits P)

def FastName (q : ℕ → QCode) (x : ℝ) : Prop :=
  ∀ n, |((q n).val : ℝ) - x| ≤ (1/2 : ℝ)^n

/-- Every fast Cauchy name computes g, and some such name has exactly its degree.
Other names can contain additional information in their rational codes. -/
def HasRealDegree (x : ℝ) (g : ℕ →. ℕ) : Prop :=
  (∀ q, FastName q x → g ≤ᵀ totalOracle q) ∧
  ∃ q, FastName q x ∧ totalOracle q ≡ᵀ g

theorem digitSum_oracle_iff (hw : Computable w) (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) (P : ℕ → Prop) (O : Set (ℕ →. ℕ)) :
    IsComputableRealIn O (digitSum w P) ↔ RecursiveIn O (setOracle P) :=
  ⟨fun hx => bits_of_name hw hp hs hx, fun hb => name_of_bits hw hp hs hb⟩

/-- The oracle definition agrees with ordinary computability when no oracle is available. -/
@[simp] theorem isComputableRealIn_empty {x : ℝ} :
    IsComputableRealIn ∅ x ↔ IsComputableReal x := by
  constructor
  · rintro ⟨q, hq, ha⟩
    exact ⟨q, recursiveIn_empty_iff.mp hq, ha⟩
  · rintro ⟨q, hq, ha⟩
    exact ⟨q, hq.computableIn, ha⟩

/-- Equivalently, the same oracle sets compute a name of x as compute g. -/
theorem hasRealDegree_iff {x : ℝ} {g : ℕ →. ℕ} :
    HasRealDegree x g ↔ ∀ O, IsComputableRealIn O x ↔ RecursiveIn O g := by
  constructor
  · rintro ⟨lower, q, hq, hle, _⟩ O
    constructor
    · rintro ⟨r, hr, hname⟩
      exact (lower r hname).subst fun f hf => by
        rw [Set.mem_singleton_iff.mp hf]
        exact hr
    · intro hg
      exact ⟨q, hle.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf]), hq⟩
  · intro h
    have lower : ∀ q, FastName q x → g ≤ᵀ totalOracle q := by
      intro q hq
      exact (h _).mp ⟨q, TuringReducible.refl (totalOracle q), hq⟩
    obtain ⟨q, hc, hq⟩ := (h _).mpr (TuringReducible.refl g)
    exact ⟨lower, q, hq, hc, lower q hq⟩

theorem digitSum_degree (hw : Computable w) (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) (P : ℕ → Prop) :
    HasRealDegree (digitSum w P) (setOracle P) :=
  hasRealDegree_iff.mpr (digitSum_oracle_iff hw hp hs P)

/-- Every c.e. set has the same degree as a left-c.e. real in this fixed
family. No channel construction or transfer of the degree is assumed. -/
theorem quarterSum_ce_degree (hP : REPred P) :
    LeftCE (digitSum quarterWeights P) ∧
    HasRealDegree (digitSum quarterWeights P) (setOracle P) :=
  ⟨digitSum_leftCE quarterWeights_comp quarterWeights_pos quarterWeights_sep hP,
    digitSum_degree quarterWeights_comp quarterWeights_pos quarterWeights_sep P⟩

theorem haltingSum_degree (hw : Computable w) (hp : ∀ i, 0 < (w i).val)
    (hs : ∀ i, (w (i+1)).val ≤ (w i).val / 4) :
    HasRealDegree (digitSum w Halts) (setOracle Halts) :=
  digitSum_degree hw hp hs Halts

/-- An explicit noncomputable left-c.e. real of degree 0'. -/
theorem quarterSum_degree :
    LeftCE (digitSum quarterWeights Halts) ∧
    ¬ IsComputableReal (digitSum quarterWeights Halts) ∧
    HasRealDegree (digitSum quarterWeights Halts) (setOracle Halts) :=
  ⟨quarterSum_leftCE_noncomputable.1, quarterSum_leftCE_noncomputable.2,
    haltingSum_degree quarterWeights_comp quarterWeights_pos quarterWeights_sep⟩

end Networks
#print axioms Networks.halts_complete
#print axioms Networks.digitSum_leftCE
#print axioms Networks.digitSum_degree
#print axioms Networks.quarterSum_ce_degree
#print axioms Networks.quarterSum_degree
