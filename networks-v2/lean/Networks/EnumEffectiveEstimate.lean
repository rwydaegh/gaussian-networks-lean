import Networks.EnumEffectiveCore

/-!
The weight of a finite table is approximated from below, with no validity
assumptions on the table. The existence of a successful stage is exactly the
strict inequality on the true weight. Using the same stage for all interval
probabilities is sufficient by continuity of a finite sum of finite products.
-/
noncomputable section
namespace Networks.Enum.Table

open Capacity Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Uniform rational lower approximation of scalar Gaussian probabilities. -/
def IntervalSpec (g : IntervalStream) : Prop :=
  ∀ a b : QCode, (∀ k : ℕ, 0 ≤ (g ((a,b),k)).val ∧
    ((g ((a,b),k)).val : ℝ) ≤ (gaussianReal 0 1).real (Set.Ico (a.val : ℝ) (b.val : ℝ))) ∧
    Tendsto (fun k : ℕ => ((g ((a,b),k)).val : ℝ)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Ico (a.val : ℝ) (b.val : ℝ))))

variable {g : IntervalStream}

theorem rawLower_le (hg : IntervalSpec g) (ι : Type) [Fintype ι] (r : Table) (k : ℕ) :
    ((rawLower g (Fintype.card (Option ι)) r k).val : ℝ) ≤ mass r.m (paths ι r) := by
  rw [rawLower_val, mass]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  have hn (i : Option ι) (j : Fin r.n) : 0 ≤
      ((g ((r.lo a.val (node i) j.val, r.hi a.val (node i) j.val), k)).val : ℝ) :=
    Rat.cast_nonneg.mpr ((hg _ _).1 k).1
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg (fun j _ => hn i j)) ?_
  intro i _
  refine Finset.prod_le_prod₀ (fun j _ => hn i j) (fun j _ => ?_)
  exact ((hg (r.lo a.val (node i) j.val) (r.hi a.val (node i) j.val)).1 k).2

theorem rawLower_tendsto (hg : IntervalSpec g) (ι : Type) [Fintype ι] (r : Table) :
    Tendsto (fun k => ((rawLower g (Fintype.card (Option ι)) r k).val : ℝ))
      atTop (𝓝 (mass r.m (paths ι r))) := by
  simp_rw [rawLower_val, mass]
  refine Tendsto.div_const (tendsto_finsetSum _ (fun a _ => ?_)) _
  refine tendsto_finsetProd _ (fun i _ => tendsto_finsetProd _ (fun j _ => ?_))
  exact (hg (r.lo a.val (node i) j.val) (r.hi a.val (node i) j.val)).2

/-- Compare 1 against t plus the rational lower estimate. -/
def compareMass (g : IntervalStream) (d : ℕ) (p : Table × QCode × ℕ) : Bool :=
  decide (QCode.val (1,0,0) < (QCode.add p.2.1 (rawLower g d p.1 p.2.2)).val)

private theorem compare_comp {A : Type} [Primcodable A] {f h : A → QCode}
    (hf : Computable f) (hh : Computable h) :
    Computable (fun p => decide (QCode.val (1,0,0) < (QCode.add (f p) (h p)).val)) :=
  QCode.lt_comp.comp (Computable.const (1,0,0)) (QCode.add_comp.comp hf hh)

theorem compareMass_comp (hg : Computable g) : Computable₂ (compareMass g) := by
  have hproj : Computable (fun p : ℕ × Table × QCode × ℕ => (p.1, p.2.1, p.2.2.2)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have ht : Computable (fun p : ℕ × Table × QCode × ℕ => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hc := (rawLower_comp hg).comp hproj
  exact Computable₂.mk (compare_comp ht hc)

theorem compareMass_iff_stage (g : IntervalStream) (d : ℕ) (r : Table) (t : QCode) (k : ℕ) :
    compareMass g d (r,t,k) = true ↔
      1 - (t.val : ℝ) < ((rawLower g d r k).val : ℝ) := by
  rw [compareMass, decide_eq_true_eq, QCode.val_add, ← Rat.cast_lt (K := ℝ),
    Rat.cast_add, sub_lt_iff_lt_add', show (QCode.val (1,0,0) : ℝ) = 1 by norm_num [QCode.val]]

theorem compareMass_iff (hg : IntervalSpec g) (ι : Type) [Fintype ι] (r : Table) (t : QCode) :
    (∃ k, compareMass g (Fintype.card (Option ι)) (r,t,k) = true) ↔
      1 - (t.val : ℝ) < mass r.m (paths ι r) := by
  simp_rw [compareMass_iff_stage]
  constructor
  · rintro ⟨k, hk⟩
    exact hk.trans_le (rawLower_le hg ι r k)
  · intro h
    exact ((rawLower_tendsto hg ι r).eventually (lt_mem_nhds h)).exists

end Networks.Enum.Table

