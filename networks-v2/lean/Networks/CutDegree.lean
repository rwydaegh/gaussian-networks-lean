import Networks.Degree

/-!
The degree converse in `consolidation/capacities/sections/introduction.tex`.
A lower semicomputable real has a c.e. rational lower cut. To recover a
name from the cut we search for a rational interval of a specified width.
The reduction in the opposite direction treats rational reals separately.
-/

noncomputable section

namespace Networks

open Capacity Degree
open scoped Classical Computability

/-- The strict lower cut, using the standard numbering of rational codes.
Different codes may represent the same rational. -/
def rationalCut (x : ℝ) (i : ℕ) : Prop :=
  ((Denumerable.ofNat QCode i).val : ℝ) < x

theorem LeftCE.cut_re {x : ℝ} (hx : LeftCE x) : REPred (rationalCut x) := by
  obtain ⟨q, hq, _, hsup⟩ := hx
  let test (i n : ℕ) := decide ((Denumerable.ofNat QCode i).val < (q n).val)
  have ht : Computable₂ test :=
    QCode.lt_comp.comp ((Computable.ofNat QCode).comp Computable.fst)
      (hq.comp Computable.snd)
  have hsearch : Partrec (fun i => Nat.rfind fun n => Part.some (test i n)) :=
    Partrec.rfind ht.partrec.to₂
  refine hsearch.dom_re.of_eq fun i => Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    have hlt : ((Denumerable.ofNat QCode i).val : ℝ) < (q n).val := by
      rw [Rat.cast_lt]
      simpa [test, eq_comm] using hn
    exact hlt.trans_le (hsup.1 (Set.mem_range_self n))
  · intro h
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff hsup).mp h
    have hlt := (Rat.cast_lt (K := ℝ)).mp hn
    exact ⟨n, by simpa [test] using hlt, fun _ => trivial⟩

namespace CutDegree

variable {O : Set (ℕ →. ℕ)}

/-- Unbounded search with an oracle, when a successful test always exists. -/
theorem search {p : ℕ × ℕ → Bool} (hp : ComputableIn O p)
    (hex : ∀ i, ∃ n, p (i,n)) :
    ∃ f : ℕ → ℕ, ComputableIn O f ∧ ∀ i, p (i, f i) := by
  have ht : ComputableIn O (fun a : ℕ × ℕ => cond (p a) (0 : ℕ) 1) :=
    branch hp (.const 0) (.const 1)
  have hr : RecursiveIn O (fun i => Nat.rfind (fun n => Part.some (p (i,n)))) := by
    apply RecursiveIn.iff_nat.mpr
    unfold ComputableIn RecursiveIn at ht
    refine ht.rfind.of_eq fun i => ?_
    apply congrArg Nat.rfind
    funext n
    cases h : p (i,n) <;> simp [h]
  have hm : ∀ i, ∃ n, n ∈ Nat.rfind (fun k => Part.some (p (i,k))) := by
    intro i
    obtain ⟨n, hn⟩ := hex i
    exact Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨n, by simp [hn], fun _ => trivial⟩)
  choose f hf using hm
  refine ⟨f, hr.of_eq_tot hf, fun i => ?_⟩
  exact (Part.mem_some_iff.mp (Nat.rfind_spec (hf i))).symm

/-- The rational error radius of the nth approximation. -/
def rad (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (1, 0, 0) (fun _ s => QCode.mul s (1, 0, 1)) n

theorem rad_comp : Computable rad :=
  Computable.nat_rec (h := fun _ p => QCode.mul p.2 (1, 0, 1))
    Computable.id (Computable.const (1, 0, 0))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (1, 0, 1))).to₂

theorem rad_val (n : ℕ) : ((rad n).val : ℝ) = (1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num [rad, QCode.val]
  | succ n ih =>
    change ((QCode.mul (rad n) (1,0,1)).val : ℝ) = _
    rw [QCode.val_mul, Rat.cast_mul, ih, pow_succ]
    norm_num [QCode.val]

private theorem cut_bit (x : ℝ) (a : QCode) :
    bits (rationalCut x) (Encodable.encode a) = true ↔ (a.val : ℝ) < x := by
  simp only [bits, rationalCut, decide_eq_true_eq, Denumerable.ofNat_encode]

/-- Search the rational codes for a lower endpoint a with a < x ≤ a + 2^(-n). -/
theorem name_of_cut {x : ℝ} (hc : ComputableIn O (bits (rationalCut x))) :
    IsComputableRealIn O x := by
  let a (p : ℕ × ℕ) := Denumerable.ofNat QCode p.2
  let b (p : ℕ × ℕ) := QCode.add (a p) (rad p.1)
  let bit (c : QCode) := bits (rationalCut x) (Encodable.encode c)
  let good (p : ℕ × ℕ) := cond (bit (a p)) (cond (bit (b p)) false true) false
  have ha : Computable a := (Computable.ofNat QCode).comp Computable.snd
  have hb : Computable b := QCode.add_comp.comp ha (rad_comp.comp Computable.fst)
  have hbit : ComputableIn O bit := comp hc Computable.encode.computableIn
  have hg : ComputableIn O good :=
    branch (comp hbit ha.computableIn)
      (branch (comp hbit hb.computableIn) (.const false) (.const true)) (.const false)
  have hiff (p : ℕ × ℕ) : good p ↔
      ((a p).val : ℝ) < x ∧ x ≤ ((a p).val : ℝ) + (1/2 : ℝ)^p.1 := by
    have aux (l r : Bool) : cond l (cond r false true) false = true ↔
        l = true ∧ ¬ r = true := by cases l <;> cases r <;> simp
    dsimp only [good, bit, b]
    rw [aux, cut_bit, cut_bit, not_lt, QCode.val_add, Rat.cast_add, rad_val]
  have hex : ∀ n : ℕ, ∃ i, good (n,i) := by
    intro n
    obtain ⟨r, hr, h⟩ := exists_rat_btwn (sub_lt_self x (by positivity : 0 < (1/2 : ℝ)^n))
    obtain ⟨c, rfl⟩ := QCode.surjective_val r
    refine ⟨Encodable.encode c, (hiff _).mpr ?_⟩
    simp only [a, Denumerable.ofNat_encode]
    exact ⟨h, by linarith⟩
  obtain ⟨f, hf, hgood⟩ := search hg hex
  refine ⟨_, comp (Computable.ofNat QCode).computableIn hf, fun n => ?_⟩
  have ⟨hl, hu⟩ := (hiff _).mp (hgood n)
  change |((a (n, f n)).val : ℝ) - x| ≤ (1/2 : ℝ)^n
  rw [abs_of_neg (sub_neg.mpr hl)]
  exact neg_le_iff_add_nonneg.mpr (by linarith)

/-- For a fixed rational x, the algorithm may use a fixed code for x. -/
theorem cut_of_rat (r : ℚ) : ComputableIn O (bits (rationalCut (r : ℝ))) := by
  obtain ⟨c, rfl⟩ := QCode.surjective_val r
  have ht := (QCode.lt_comp.comp (Computable.ofNat QCode) (Computable.const c)).computableIn
    (O := O)
  refine Degree.congr ht fun i => Bool.eq_iff_iff.mpr ?_
  simp only [bits, rationalCut, decide_eq_true_eq, Rat.cast_lt]

/-- At irrational x, the interval about the nth approximation eventually
misses each fixed rational. Compare its two ends to the query in parallel. -/
theorem cut_of_irrational {x : ℝ} (hirr : ∀ r : ℚ, (r : ℝ) ≠ x)
    (hx : IsComputableRealIn O x) : ComputableIn O (bits (rationalCut x)) := by
  obtain ⟨q, hq, hname⟩ := hx
  let a := Denumerable.ofNat QCode
  let below (p : ℕ × ℕ) := decide ((QCode.add (a p.1) (rad p.2)).val < (q p.2).val)
  let above (p : ℕ × ℕ) := decide ((QCode.add (q p.2) (rad p.2)).val < (a p.1).val)
  let ready (p : ℕ × ℕ) := cond (below p) true (above p)
  have ha : ComputableIn O (fun p : ℕ × ℕ => a p.1) :=
    ((Computable.ofNat QCode).comp Computable.fst).computableIn
  have hr : ComputableIn O (fun p : ℕ × ℕ => rad p.2) :=
    (rad_comp.comp Computable.snd).computableIn
  have hq' : ComputableIn O (fun p : ℕ × ℕ => q p.2) := comp hq .snd
  have hb : ComputableIn O below :=
    comp₂ QCode.lt_comp (comp₂ QCode.add_comp ha hr) hq'
  have hu : ComputableIn O above :=
    comp₂ QCode.lt_comp (comp₂ QCode.add_comp hq' hr) ha
  have hc : ComputableIn O ready := branch hb (.const true) hu
  have b_iff (i n : ℕ) : below (i,n) ↔
      ((a i).val : ℝ) + (1/2 : ℝ)^n < (q n).val := by
    simp only [below, decide_eq_true_eq, QCode.val_add, ← Rat.cast_lt (K := ℝ),
      Rat.cast_add, rad_val]
  have u_iff (i n : ℕ) : above (i,n) ↔
      ((q n).val : ℝ) + (1/2 : ℝ)^n < (a i).val := by
    simp only [above, decide_eq_true_eq, QCode.val_add, ← Rat.cast_lt (K := ℝ),
      Rat.cast_add, rad_val]
  have r_iff (i n : ℕ) : ready (i,n) ↔ below (i,n) ∨ above (i,n) := by
    dsimp only [ready]
    cases below (i,n) <;> simp
  have hex : ∀ i, ∃ n, ready (i,n) := by
    intro i
    rcases (hirr (a i).val).lt_or_gt with h | h
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr h))
        (by norm_num : (1/2 : ℝ) < 1)
      refine ⟨n, (r_iff i n).mpr (.inl ((b_iff i n).mpr ?_))⟩
      linarith [(abs_le.mp (hname n)).1]
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr h))
        (by norm_num : (1/2 : ℝ) < 1)
      refine ⟨n, (r_iff i n).mpr (.inr ((u_iff i n).mpr ?_))⟩
      linarith [(abs_le.mp (hname n)).2]
  obtain ⟨f, hf, hready⟩ := search hc hex
  refine Degree.congr (comp hb (pair .id hf)) fun i => Bool.eq_iff_iff.mpr ?_
  change below (i, f i) = true ↔ bits (rationalCut x) i = true
  rw [bits, decide_eq_true_eq (p := rationalCut x i)]
  change below (i, f i) = true ↔ ((a i).val : ℝ) < x
  constructor
  · intro h
    linarith [(b_iff i (f i)).mp h, (abs_le.mp (hname (f i))).2]
  · intro h
    rcases (r_iff i (f i)).mp (hready i) with h' | h'
    · exact h'
    · linarith [(u_iff i (f i)).mp h', (abs_le.mp (hname (f i))).1]

end CutDegree

/-- This statement is pointwise in x. A single procedure deciding strict
comparisons for arbitrary Cauchy names, including equality, is not required. -/
theorem rationalCut_degree (x : ℝ) : HasRealDegree x (setOracle (rationalCut x)) := by
  refine hasRealDegree_iff.mpr fun O => ⟨?_, fun hc => CutDegree.name_of_cut hc⟩
  intro hx
  by_cases h : ∃ r : ℚ, (r : ℝ) = x
  · obtain ⟨r, rfl⟩ := h
    exact CutDegree.cut_of_rat r
  · exact CutDegree.cut_of_irrational (fun r hr => h ⟨r, hr⟩) hx

/-- Each left-c.e. real has the degree of a c.e. set. -/
theorem LeftCE.exists_ce_degree {x : ℝ} (hx : LeftCE x) :
    ∃ P : ℕ → Prop, REPred P ∧ HasRealDegree x (setOracle P) :=
  ⟨rationalCut x, hx.cut_re, rationalCut_degree x⟩

/-- A degree occurs among left-c.e. reals exactly when it is a c.e. degree.
The reverse implication uses the fixed weights of Networks.Degree. -/
theorem leftCE_degree_iff (g : ℕ →. ℕ) :
    (∃ x : ℝ, LeftCE x ∧ HasRealDegree x g) ↔
    ∃ P : ℕ → Prop, REPred P ∧ setOracle P ≡ᵀ g := by
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨P, hp, hd⟩ := hx.exists_ce_degree
    refine ⟨P, hp, ?_, ?_⟩
    · exact (hasRealDegree_iff.mp hd _).mp
        ((hasRealDegree_iff.mp hg _).mpr (TuringReducible.refl g))
    · exact (hasRealDegree_iff.mp hg _).mp
        ((hasRealDegree_iff.mp hd _).mpr (TuringReducible.refl (setOracle P)))
  · rintro ⟨P, hp, h₁, h₂⟩
    obtain ⟨hx, hd⟩ := quarterSum_ce_degree hp
    refine ⟨_, hx, hasRealDegree_iff.mpr fun O => ?_⟩
    rw [hasRealDegree_iff.mp hd O]
    exact ⟨fun h => h₂.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf]),
      fun h => h₁.subst (fun f hf => by rwa [Set.mem_singleton_iff.mp hf])⟩

end Networks

#print axioms Networks.LeftCE.cut_re
#print axioms Networks.rationalCut_degree
#print axioms Networks.LeftCE.exists_ce_degree
#print axioms Networks.leftCE_degree_iff
