import Networks.Digits
import Mathlib.Data.List.GetD
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
Computing exposed rates from a Hausdorff name. A finite rational net computes the
support in each rational direction. For a unique maximum of the sum we search
for matching upper bounds on the two coordinates, using only four support
queries at each stage. Compactness proves termination without an a priori
modulus for the rate at which near-maximizers approach the maximum.
-/

noncomputable section

namespace Networks

open Capacity

abbrev QPoint := QCode × QCode

/-- A nonempty finite cloud at stage n is indexed by i = 0, …, last n.
Both inclusions use the maximum norm, so its Hausdorff error is at most 2⁻ⁿ. -/
def IsComputableRegion (K : Set (ℝ × ℝ)) : Prop :=
  ∃ (last : ℕ → ℕ) (point : ℕ → ℕ → QPoint), Computable last ∧ Computable₂ point ∧
    ∀ n, (∀ z ∈ K, ∃ i ≤ last n,
      |((point n i).1.val : ℝ) - z.1| ≤ (1/2 : ℝ)^n ∧
      |((point n i).2.val : ℝ) - z.2| ≤ (1/2 : ℝ)^n) ∧
    (∀ i ≤ last n, ∃ z ∈ K,
      |((point n i).1.val : ℝ) - z.1| ≤ (1/2 : ℝ)^n ∧
      |((point n i).2.val : ℝ) - z.2| ≤ (1/2 : ℝ)^n)

/-- Uniform support computation, with two rational weights and a precision. -/
def IsComputableSupport (K : Set (ℝ × ℝ)) : Prop :=
  ∃ f : QPoint → ℕ → QCode, Computable₂ f ∧ ∀ w n,
    |((f w n).val : ℝ) - sSup ((fun z : ℝ × ℝ =>
      (w.1.val : ℝ) * z.1 + (w.2.val : ℝ) * z.2) '' K)| ≤ (1/2 : ℝ)^n

namespace Region

private def dot (w q : QPoint) : QCode :=
  QCode.add (QCode.mul w.1 q.1) (QCode.mul w.2 q.2)

private theorem dot_comp : Computable₂ dot :=
  QCode.add_comp.comp
    (QCode.mul_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.snd.comp Computable.snd))

private def bigger (x y : QCode) : QCode :=
  cond (decide (x.val < y.val)) y x

private theorem bigger_comp : Computable₂ bigger :=
  Computable.cond QCode.lt_comp Computable.snd Computable.fst

private theorem bigger_val (x y : QCode) : (bigger x y).val = max x.val y.val := by
  by_cases h : x.val < y.val
  · simp [bigger, h, max_eq_right h.le]
  · simp [bigger, h, max_eq_left (le_of_not_gt h)]

private def peak (f : ℕ → QCode) (m : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (f 0) (fun i a => bigger a (f (i+1))) m

private theorem peak_comp {α : Type} [Primcodable α] {f : α → ℕ → QCode}
    {m : α → ℕ} (hf : Computable₂ f) (hm : Computable m) :
    Computable fun a => peak (f a) (m a) := by
  apply Computable.nat_rec (h := fun a p => bigger p.2 (f a (p.1+1))) hm
    (hf.comp Computable.id (Computable.const 0))
  exact (bigger_comp.comp (Computable.snd.comp Computable.snd)
    (hf.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂

private theorem peak_spec (f : ℕ → QCode) (m : ℕ) :
    (∀ i ≤ m, (f i).val ≤ (peak f m).val) ∧ ∃ i ≤ m, (peak f m).val = (f i).val := by
  induction m with
  | zero => exact ⟨fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; exact le_rfl,
      0, le_rfl, rfl⟩
  | succ m ih =>
    change (∀ i ≤ m+1, (f i).val ≤ (bigger (peak f m) (f (m+1))).val) ∧
      ∃ i ≤ m+1, (bigger (peak f m) (f (m+1))).val = (f i).val
    rw [bigger_val]
    constructor
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · exact le_max_right _ _
      · exact (ih.1 i (Nat.le_of_lt_succ h)).trans (le_max_left _ _)
    · rcases le_total (peak f m).val (f (m+1)).val with h | h
      · exact ⟨m+1, le_rfl, max_eq_right h⟩
      · obtain ⟨i, hi, he⟩ := ih.2
        exact ⟨i, Nat.le_succ_of_le hi, (max_eq_left h).trans he⟩

private def cost (q : QCode) : ℕ := q.1 + q.2.1

private theorem cost_comp : Computable cost :=
  (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp

private theorem cost_bound (q : QCode) : |(q.val : ℝ)| ≤ cost q := by
  simp only [QCode.val, cost, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_one, Nat.cast_add, abs_div, abs_of_pos (by positivity : 0 < (q.2.2 : ℝ) + 1)]
  refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) q.2.1]

private def precision (w : QPoint) (n : ℕ) := n + (cost w.1 + cost w.2)

private theorem precision_comp : Computable₂ precision :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_add.to_comp.comp (cost_comp.comp (Computable.fst.comp Computable.fst))
      (cost_comp.comp (Computable.snd.comp Computable.fst)))

private theorem dot_err (w q : QPoint) (z : ℝ × ℝ) (n : ℕ)
    (h₁ : |(q.1.val : ℝ) - z.1| ≤ (1/2 : ℝ)^(precision w n))
    (h₂ : |(q.2.val : ℝ) - z.2| ≤ (1/2 : ℝ)^(precision w n)) :
    |((dot w q).val : ℝ) - (w.1.val * z.1 + w.2.val * z.2)| ≤ (1/2 : ℝ)^n := by
  let c := cost w.1 + cost w.2
  have hc : |(w.1.val : ℝ)| + |(w.2.val : ℝ)| ≤ 2 ^ c := by
    refine (add_le_add (cost_bound w.1) (cost_bound w.2)).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := c)).le
  simp only [dot, QCode.val_add, QCode.val_mul, Rat.cast_add, Rat.cast_mul]
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  change (2 : ℝ)^c * (1/2 : ℝ)^(n+c) ≤ _
  rw [pow_add _ n c, mul_left_comm, ← mul_pow]
  norm_num

private theorem support_spec {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hne : K.Nonempty)
    (a b : ℝ) :
    IsGreatest ((fun z : ℝ × ℝ => a * z.1 + b * z.2) '' K)
      (sSup ((fun z : ℝ × ℝ => a * z.1 + b * z.2) '' K)) :=
  (hc.image (f := fun z => a * z.1 + b * z.2)
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    ).isGreatest_sSup (hne.image _)

end Region

open Region

variable {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}

/-- The support is computable uniformly in both rational weights. For a requested
precision n the net is refined by the sum of the unsigned numerator bounds. -/
theorem IsComputableRegion.computable_support (hK : IsComputableRegion K)
    (hc : IsCompact K) : IsComputableSupport K := by
  obtain ⟨last, point, hl, hpt, hn⟩ := hK
  obtain ⟨z, hz, _⟩ := (hn 0).2 0 (Nat.zero_le _)
  let score (a : QPoint × ℕ) (i : ℕ) := dot a.1 (point (precision a.1 a.2) i)
  have hs : Computable₂ score :=
    (dot_comp.comp (Computable.fst.comp Computable.fst)
      (hpt.comp (Computable.comp (show Computable (fun a : QPoint × ℕ =>
        precision a.1 a.2) from precision_comp) Computable.fst) Computable.snd)).to₂
  refine ⟨fun w n => peak (score (w,n)) (last (precision w n)),
    (peak_comp hs (hl.comp precision_comp)).to₂, ?_⟩
  intro w n
  have hm := support_spec hc ⟨z, hz⟩ w.1.val w.2.val
  have hp := peak_spec (score (w,n)) (last (precision w n))
  rw [abs_le]
  constructor
  · obtain ⟨x, hx, he⟩ := hm.1
    obtain ⟨i, hi, h₁, h₂⟩ := (hn (precision w n)).1 x hx
    have hg := (abs_le.mp (dot_err w _ x n h₁ h₂)).1
    have ht : ((dot w (point (precision w n) i)).val : ℝ) ≤
        (peak (score (w,n)) (last (precision w n))).val := by
      exact Rat.cast_le.mpr (hp.1 i hi)
    dsimp only at he
    linarith only [he, hg, ht]
  · obtain ⟨i, hi, he⟩ := hp.2
    obtain ⟨x, hx, h₁, h₂⟩ := (hn (precision w n)).2 i hi
    have hg := (abs_le.mp (dot_err w _ x n h₁ h₂)).2
    have ht := hm.2 (Set.mem_image_of_mem _ hx)
    rw [he]
    change ((dot w (point (precision w n) i)).val : ℝ) - _ ≤ _
    linarith only [ht, hg]

theorem IsComputableSupport.support (hK : IsComputableSupport K) (a b : ℚ) :
    IsComputableReal (sSup ((fun z : ℝ × ℝ => (a : ℝ) * z.1 + (b : ℝ) * z.2) '' K)) := by
  obtain ⟨f, hf, he⟩ := hK
  obtain ⟨u, rfl⟩ := QCode.surjective_val a
  obtain ⟨v, rfl⟩ := QCode.surjective_val b
  exact ⟨_, hf.comp (Computable.const (u,v)) Computable.id, he (u,v)⟩

/-- In particular, a single noncomputable rationally weighted support rules out
a Hausdorff algorithm for the region. -/
theorem IsComputableRegion.support (hK : IsComputableRegion K) (hc : IsCompact K)
    (a b : ℚ) :
    IsComputableReal (sSup ((fun z : ℝ × ℝ => (a : ℝ) * z.1 + (b : ℝ) * z.2) '' K)) :=
  (hK.computable_support hc).support a b

namespace Region

/-- On a compact set, an arbitrarily large integer price on loss in the sum
brings the maximum of any continuous secondary objective down to its value at
the unique sum optimizer. The positive part makes the open cover increasing
even outside the region. -/
private theorem price_bound (hc : IsCompact K)
    (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (hu : ∀ z ∈ K, z.1 + z.2 = p.1 + p.2 → z = p)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
      g z + n * (z.1 + z.2) < g p + ε + n * (p.1 + p.2) := by
  let loss (z : ℝ × ℝ) := p.1 + p.2 - (z.1 + z.2)
  let U (n : ℕ) := {z | g z < g p + ε + n * max (loss z) 0}
  have hopen : ∀ n, IsOpen (U n) := by
    intro n
    exact isOpen_lt hg (continuous_const.add (continuous_const.mul
      ((continuous_const.sub (continuous_fst.add continuous_snd)).max continuous_const)))
  have hmono : Monotone U := by
    intro m n h z hz
    exact lt_of_lt_of_le hz (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (le_max_right (loss z) 0)) _)
  have hcov : K ⊆ ⋃ n, U n := by
    intro z hz
    apply Set.mem_iUnion.mpr
    rcases (hmax z hz).eq_or_lt with he | lt
    · rw [hu z hz he]
      exact ⟨0, by simp [U, hε]⟩
    · have hpos : 0 < loss z := sub_pos.mpr lt
      obtain ⟨n, hn⟩ := exists_nat_gt ((g z - (g p + ε)) / loss z)
      refine ⟨n, ?_⟩
      change g z < g p + ε + n * max (loss z) 0
      rw [max_eq_left hpos.le]
      linarith [(div_lt_iff₀ hpos).mp hn]
  obtain ⟨N, hN⟩ := hc.elim_directed_cover U hopen hcov hmono.directed_le
  refine ⟨N, fun n hn z hz => ?_⟩
  have h : g z < g p + ε + n * max (loss z) 0 := hmono hn (hN hz)
  rw [max_eq_left (sub_nonneg.mpr (hmax z hz))] at h
  linarith

private def radius (n : ℕ) : QCode :=
  Nat.rec (motive := fun _ => QCode) (1,0,0) (fun _ q => QCode.mul q (1,0,1)) n

private theorem radius_comp : Computable radius :=
  Computable.nat_rec (h := fun _ p => QCode.mul p.2 (1,0,1)) Computable.id
    (Computable.const (1,0,0))
    (QCode.mul_comp.comp (Computable.snd.comp Computable.snd) (Computable.const (1,0,1))).to₂

private theorem radius_val (n : ℕ) : ((radius n).val : ℝ) = (1/2 : ℝ)^n := by
  induction n with
  | zero => norm_num [radius, QCode.val]
  | succ n ih =>
    change ((QCode.mul (radius n) (1,0,1)).val : ℝ) = _
    rw [QCode.val_mul, Rat.cast_mul, ih, pow_succ]
    norm_num [QCode.val]

private def whole (n : ℕ) : QCode := (n,0,0)

private theorem whole_comp : Computable whole :=
  Computable.id.pair (Computable.const (0,0))

private theorem whole_val (n : ℕ) : ((whole n).val : ℝ) = n := by
  norm_num [whole, QCode.val]

/-- Approximate H(n+a,n+b) − H(n,n). Adding twice the error radius
gives an upper bound on the secondary objective a·p₁ + b·p₂. -/
private def upper (f : QPoint → ℕ → QCode) (a b : ℕ) (n : ℕ) : QCode :=
  QCode.add (f (whole (n+a), whole (n+b)) n)
    (QCode.add (QCode.mul (0,1,0) (f (whole n, whole n) n))
      (QCode.mul (2,0,0) (radius n)))

private theorem upper_comp {f : QPoint → ℕ → QCode} (hf : Computable₂ f) (a b : ℕ) :
    Computable (upper f a b) :=
  QCode.add_comp.comp
    (hf.comp ((whole_comp.comp (Primrec.nat_add.to_comp.comp Computable.id
      (Computable.const a))).pair (whole_comp.comp
        (Primrec.nat_add.to_comp.comp Computable.id (Computable.const b)))) Computable.id)
    (QCode.add_comp.comp
      (QCode.mul_comp.comp (Computable.const (0,1,0))
        (hf.comp (whole_comp.pair whole_comp) Computable.id))
      (QCode.mul_comp.comp (Computable.const (2,0,0)) radius_comp))

private def Accurate (K : Set (ℝ × ℝ)) (f : QPoint → ℕ → QCode) : Prop :=
  ∀ w n, |((f w n).val : ℝ) - sSup ((fun z : ℝ × ℝ =>
    (w.1.val : ℝ) * z.1 + (w.2.val : ℝ) * z.2) '' K)| ≤ (1/2 : ℝ)^n

private theorem Accurate.at_whole {f : QPoint → ℕ → QCode} (hf : Accurate K f)
    (a b n : ℕ) :
    |((f (whole a, whole b) n).val : ℝ) -
      sSup ((fun z : ℝ × ℝ => (a : ℝ) * z.1 + (b : ℝ) * z.2) '' K)| ≤ (1/2 : ℝ)^n := by
  simpa only [whole_val] using hf (whole a, whole b) n

private theorem Accurate.sum {f : QPoint → ℕ → QCode} (hf : Accurate K f)
    (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2) (m n : ℕ) :
    |((f (whole m, whole m) n).val : ℝ) -
      m * (p.1 + p.2)| ≤ (1/2 : ℝ)^n := by
  have hg : IsGreatest ((fun z : ℝ × ℝ => (m : ℝ) * z.1 + (m : ℝ) * z.2) '' K)
      (m * (p.1 + p.2)) := by
    refine ⟨⟨p, hp, (mul_add _ _ _).symm⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hmax z hz) (by positivity)
  rw [← hg.csSup_eq]
  exact hf.at_whole m m n

private theorem upper_spec {f : QPoint → ℕ → QCode} (hf : Accurate K f)
    (hc : IsCompact K) (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (a b n : ℕ) :
    a * p.1 + b * p.2 ≤ ((upper f a b n).val : ℝ) ∧
    ∃ z ∈ K, ((upper f a b n).val : ℝ) ≤
      a * z.1 + b * z.2 + n * (z.1 + z.2) - n * (p.1 + p.2) + 4 * (1/2 : ℝ)^n := by
  have h := abs_le.mp (hf.at_whole (n+a) (n+b) n)
  have h' := abs_le.mp (hf.sum hp hmax n n)
  have hm := support_spec hc ⟨p, hp⟩ (n+a : ℕ) (n+b : ℕ)
  have he := hm.2 (Set.mem_image_of_mem _ hp)
  obtain ⟨z, hz, hz'⟩ := hm.1
  simp only [upper, QCode.val_add, QCode.val_mul, Rat.cast_add, Rat.cast_mul, radius_val,
    show QCode.val (0,1,0) = -1 by norm_num [QCode.val],
    show QCode.val (2,0,0) = 2 by norm_num [QCode.val], Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat]
  simp only [Nat.cast_add] at he hz' h
  constructor
  · linarith only [he, h.1, h'.2]
  · refine ⟨z, hz, ?_⟩
    linarith only [hz', h.2, h'.1]

/-- If the two certified upper bounds together exceed a certified lower
bound for the maximum sum by less than 2⁻ᵏ, both coordinates are accurate. -/
private def accept (f : QPoint → ℕ → QCode) (k n : ℕ) : Bool :=
  decide ((QCode.add (QCode.add (upper f 1 0 n) (upper f 0 1 n)) (radius n)).val <
    (QCode.add (f (whole 1, whole 1) n) (radius k)).val)

private theorem accept_comp {f : QPoint → ℕ → QCode} (hf : Computable₂ f) :
    Computable₂ (accept f) :=
  QCode.lt_comp.comp
    (QCode.add_comp.comp (QCode.add_comp.comp ((upper_comp hf 1 0).comp Computable.snd)
      ((upper_comp hf 0 1).comp Computable.snd)) (radius_comp.comp Computable.snd))
    (QCode.add_comp.comp (hf.comp (Computable.const (whole 1, whole 1)) Computable.snd)
      (radius_comp.comp Computable.fst))

private theorem accept_iff (f : QPoint → ℕ → QCode) (k n : ℕ) :
    accept f k n = true ↔ ((upper f 1 0 n).val : ℝ) + (upper f 0 1 n).val +
      (1/2 : ℝ)^n < (f (whole 1, whole 1) n).val + (1/2 : ℝ)^k := by
  rw [accept, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  simp only [QCode.val_add, Rat.cast_add, radius_val]

private theorem accept_sound {f : QPoint → ℕ → QCode} (hf : Accurate K f)
    (hc : IsCompact K) (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    {k n : ℕ} (ht : accept f k n = true) :
    |((upper f 1 0 n).val : ℝ) - p.1| ≤ (1/2 : ℝ)^k ∧
    |((upper f 0 1 n).val : ℝ) - p.2| ≤ (1/2 : ℝ)^k := by
  have ha := (upper_spec hf hc hp hmax 1 0 n).1
  have hb := (upper_spec hf hc hp hmax 0 1 n).1
  have hs := (abs_le.mp (hf.sum hp hmax 1 n)).2
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero] at ha hb hs
  rw [accept_iff] at ht
  rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hb)]
  constructor <;> linarith only [ha, hb, hs, ht]

private theorem accept_total {f : QPoint → ℕ → QCode} (hf : Accurate K f)
    (hc : IsCompact K) (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (hu : ∀ z ∈ K, z.1 + z.2 = p.1 + p.2 → z = p)
    (k : ℕ) : ∃ n, accept f k n = true := by
  have he : 0 < (1/2 : ℝ)^k / 4 := by positivity
  obtain ⟨A, hA⟩ := price_bound hc hmax hu continuous_fst he
  obtain ⟨B, hB⟩ := price_bound hc hmax hu continuous_snd he
  let n := max (max A B) (k+5)
  have hn : (1/2 : ℝ)^n ≤ (1/2 : ℝ)^k / 32 := by
    refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      (show k+5 ≤ n from le_max_right _ _)).trans ?_
    rw [pow_add]
    norm_num
    linarith
  obtain ⟨z, hz, h₁⟩ := (upper_spec hf hc hp hmax 1 0 n).2
  obtain ⟨y, hy, h₂⟩ := (upper_spec hf hc hp hmax 0 1 n).2
  have hu₁ := hA n ((le_max_left _ _).trans (le_max_left _ _)) z hz
  have hu₂ := hB n ((le_max_right _ _).trans (le_max_left _ _)) y hy
  have hs := (abs_le.mp (hf.sum hp hmax 1 n)).1
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero] at h₁ h₂ hs
  refine ⟨n, (accept_iff f k n).mpr ?_⟩
  linarith only [hn, h₁, h₂, hu₁, hu₂, hs, he]

private theorem search {t : ℕ → ℕ → Bool} (ht : Computable₂ t)
    (h : ∀ k, ∃ n, t k n = true) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ k, t k (g k) = true := by
  have hr : Partrec fun k => Nat.rfind (t k) :=
    Partrec.rfind (Partrec.some.comp (show Computable fun a : ℕ × ℕ => t a.1 a.2 from ht)).to₂
  have hm : ∀ k, ∃ n, n ∈ Nat.rfind (t k) := by
    intro k
    obtain ⟨m, hm⟩ := h k
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' hm
    exact ⟨n, hn⟩
  choose g hg using hm
  refine ⟨g, hr.of_eq_tot hg, fun k => ?_⟩
  exact (Part.mem_some_iff.mp (Nat.rfind_spec (hg k))).symm

end Region

/-- Uniform computation of rational supports suffices to compute both coordinates
of the unique sum-maximizing point. No convexity assumption is needed. -/
theorem IsComputableSupport.unique_maximizer (hK : IsComputableSupport K) (hc : IsCompact K)
    (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (hu : ∀ z ∈ K, z.1 + z.2 = p.1 + p.2 → z = p) :
    IsComputableReal p.1 ∧ IsComputableReal p.2 := by
  obtain ⟨f, hf, he⟩ := hK
  obtain ⟨g, hg, ht⟩ := search (accept_comp hf) (accept_total he hc hp hmax hu)
  exact ⟨⟨_, (upper_comp hf 1 0).comp hg, fun k => (accept_sound he hc hp hmax (ht k)).1⟩,
    ⟨_, (upper_comp hf 0 1).comp hg, fun k => (accept_sound he hc hp hmax (ht k)).2⟩⟩

/-- A computable compact region has a computable unique sum optimizer, even
when its optimal sum has not been specified separately. -/
theorem IsComputableRegion.unique_maximizer (hK : IsComputableRegion K) (hc : IsCompact K)
    (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (hu : ∀ z ∈ K, z.1 + z.2 = p.1 + p.2 → z = p) :
    IsComputableReal p.1 ∧ IsComputableReal p.2 :=
  (hK.computable_support hc).unique_maximizer hc hp hmax hu

theorem not_computableRegion_of_unique_maximizer (hc : IsCompact K)
    (hp : p ∈ K) (hmax : ∀ z ∈ K, z.1 + z.2 ≤ p.1 + p.2)
    (hu : ∀ z ∈ K, z.1 + z.2 = p.1 + p.2 → z = p)
    (hard : ¬ (IsComputableReal p.1 ∧ IsComputableReal p.2)) :
    ¬ IsComputableRegion K :=
  fun hK => hard (hK.unique_maximizer hc hp hmax hu)

/-- Decode a list of rational points as a finite subset of the rate plane. -/
def rationalCloud (l : List QPoint) : Set (ℝ × ℝ) :=
  (fun q : QPoint => ((q.1.val : ℝ), (q.2.val : ℝ))) '' {q | q ∈ l}

/-- Equivalence with finite-list Hausdorff names in Mathlib's product metric.
The nonemptiness clauses exclude the convention that infinite extended
Hausdorff distance has real value zero. -/
theorem isComputableRegion_iff_hausdorff (hc : IsCompact K) (hne : K.Nonempty) :
    IsComputableRegion K ↔ ∃ q : ℕ → List QPoint, Computable q ∧
      ∀ n, (rationalCloud (q n)).Nonempty ∧
        Metric.hausdorffDist K (rationalCloud (q n)) ≤ (1/2 : ℝ)^n := by
  constructor
  · rintro ⟨last, point, hl, hpt, hn⟩
    let l (n : ℕ) := (List.range (last n + 1)).map (point n)
    have hcomp : Computable l := by
      have hs : Computable₂ (fun (n : ℕ) (p : ℕ × List QPoint) => p.2 ++ [point n p.1]) :=
        (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
          (hpt.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
      refine (Computable.nat_rec (Computable.succ.comp hl) (Computable.const []) hs).of_eq ?_
      intro n
      unfold l
      rw [Nat.add_one]
      generalize (last n).succ = m
      induction m with
      | zero => rfl
      | succ m ih => simp [List.range_succ, ih]
    refine ⟨l, hcomp, fun n => ?_⟩
    have hmem (i : ℕ) (hi : i ≤ last n) : point n i ∈ l n :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_iff.mpr hi), rfl⟩
    refine ⟨⟨_, point n 0, hmem 0 (Nat.zero_le _), rfl⟩,
      Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_⟩
    · intro z hz
      obtain ⟨i, hi, h₁, h₂⟩ := (hn n).1 z hz
      refine ⟨_, ⟨point n i, hmem i hi, rfl⟩, ?_⟩
      rw [dist_comm, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨h₁, h₂⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show q ∈ l n from hq)
      obtain ⟨z, hz, h₁, h₂⟩ := (hn n).2 i (Nat.le_of_lt_succ (List.mem_range.mp hi))
      refine ⟨z, hz, ?_⟩
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨h₁, h₂⟩
  · rintro ⟨q, hq, he⟩
    have hl := hq.comp Computable.succ
    refine ⟨fun n => (q (n+1)).length - 1, fun n i => (q (n+1)).getI i,
      Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hl) (Computable.const 1),
      (Primrec.list_getI.to_comp.comp (hl.comp Computable.fst) Computable.snd).to₂, ?_⟩
    intro n
    dsimp only
    obtain ⟨hne', hd⟩ := he (n+1)
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne hne' hc.isBounded
      (((q (n+1)).finite_toSet.image _).isBounded)
    have hr : Metric.hausdorffDist K (rationalCloud (q (n+1))) < (1/2 : ℝ)^n := by
      refine hd.trans_lt ?_
      rw [pow_succ]
      exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
    constructor
    · intro z hz
      obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt hz hr hfin
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show x ∈ q (n+1) from hx)
      refine ⟨i, by omega, ?_⟩
      rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
      rw [List.getI_eq_getElem _ hi]
      exact ⟨hdist.1.le, hdist.2.le⟩
    · intro i hi
      have hit : i < (q (n+1)).length := by
        obtain ⟨_, x, hx, _⟩ := hne'
        obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp (show x ∈ q (n+1) from hx)
        omega
      rw [List.getI_eq_getElem _ hit]
      obtain ⟨z, hz, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
        (show _ ∈ rationalCloud (q (n+1)) from
          ⟨(q (n+1))[i], List.getElem_mem hit, rfl⟩) hr hfin
      rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
      exact ⟨z, hz, hdist.1.le, hdist.2.le⟩

end Networks

#print axioms Networks.isComputableRegion_iff_hausdorff
#print axioms Networks.IsComputableRegion.support
#print axioms Networks.IsComputableSupport.unique_maximizer
#print axioms Networks.not_computableRegion_of_unique_maximizer
