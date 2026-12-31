import Capacity.Length
import Capacity.Gaussian
import Capacity.ChannelCode
import Capacity.GaussianEnergy
import Capacity.PerturbUpper
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A rational comparison oracle for the determinant quotient suffices for
the finite search. At any fixed precision, a finite table of rational bases
can be built into the program. No computation of an exponential or logarithm
is needed at runtime. -/

namespace Capacity

namespace QCode

private def npow (b : QCode) : ℕ → QCode
  | 0 => (1, 0, 0)
  | n + 1 => QCode.mul (npow b n) b

private theorem npow_val (b : QCode) (n : ℕ) : (npow b n).val = b.val ^ n := by
  induction n with
  | zero => norm_num [npow, QCode.val]
  | succ n ih => simp only [npow, QCode.val_mul, ih, pow_succ]

private theorem npow_comp : Computable₂ npow := by
  have step : Computable₂ (fun p : QCode × ℕ => fun s : ℕ × QCode =>
      QCode.mul s.2 p.1) :=
    Computable₂.mk (QCode.mul_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.fst))
  refine Computable₂.mk ((Computable.nat_rec Computable.snd
    (Computable.const (1, 0, 0)) step).of_eq ?_)
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih => exact congrArg (fun q => QCode.mul q p.1) ih

end QCode

namespace HaltingGap

private def positiveAll {A : Type*} (test : A → ℕ →. Bool) (a : A) : ℕ →. Bool
  | 0 => Part.some true
  | n + 1 => (positiveAll test a n).bind fun b => (test a (n + 1)).map fun c => b && c

private theorem positiveAll_partrec {A : Type*} [Primcodable A]
    {test : A → ℕ →. Bool} (htest : Partrec₂ test) : Partrec₂ (positiveAll test) := by
  have htest' : Partrec (fun t : (A × ℕ) × (ℕ × Bool) => test t.1.1 (t.2.1 + 1)) :=
    htest.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd))
  have hstep : Partrec₂ (fun a : A × ℕ => fun s : ℕ × Bool =>
      (test a.1 (s.1 + 1)).map fun c => s.2 && c) :=
    (htest'.map (Primrec.and.to_comp.comp₂
      (Computable.snd.comp (Computable.snd.comp Computable.fst)).to₂
      (Computable.snd.to₂))).to₂
  refine (Partrec.nat_rec Computable.snd (Partrec.const' (Part.some true)) hstep).of_eq ?_
  intro p
  induction p.2 with
  | zero => rfl
  | succ n ih =>
    change (_ : Part Bool).bind _ = (positiveAll test p.1 n).bind _
    rw [ih]

private theorem positiveAll_spec {A : Type*} {test : A → ℕ →. Bool} {a : A}
    {P : ℕ → Prop} (htest : ∀ k, 0 < k → ∃ b ∈ test a k, (b = true ↔ P k)) (n : ℕ) :
    ∃ b ∈ positiveAll test a n, (b = true ↔ ∀ k, 0 < k → k ≤ n → P k) := by
  induction n with
  | zero =>
    refine ⟨true, Part.mem_some _, ?_⟩
    exact ⟨fun _ _ hk hkn => (Nat.not_lt_zero _ (hk.trans_le hkn)).elim, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨b, hb, hspec⟩ := ih
    obtain ⟨c, hc, hlast⟩ := htest (n + 1) (by omega)
    refine ⟨b && c, Part.mem_bind_iff.mpr ⟨b, hb, (Part.mem_map_iff _).mpr ⟨c, hc, rfl⟩⟩, ?_⟩
    rw [Bool.and_eq_true, hspec, hlast]
    constructor
    · rintro ⟨all, last⟩ k hk hkn
      by_cases h : k ≤ n
      · exact all k hk h
      · have : k = n + 1 := by omega
        simpa [this] using last
    · intro all
      exact ⟨fun k hk hkn => all k hk (by omega), all (n + 1) (by omega) (by omega)⟩

private theorem cappedRate_nonneg {I : Type*} {R : I → ℕ → ℝ} {i : I}
    (h : 0 ≤ R i 1) (n : ℕ) : 0 ≤ cappedRate R i n := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.trans (le_max_left _ _)

/-- A finite cutoff can be evaluated to any fixed positive rational error
using only rational comparisons with an exponential of each individual rate.
The integer scale can depend on the input and block length. -/
theorem capped_approximation_of_exp_comparator {I : Type*} [Primcodable I]
    (allowed : I → Prop) (R : I → ℕ → ℝ) (scale : I × ℕ → ℕ)
    (hscale : Computable scale) (hpos : ∀ i, allowed i → ∀ k, 0 < k → 0 < scale (i, k))
    {M : ℝ} (nonneg : ∀ i, allowed i → 0 ≤ R i 1)
    (upper : ∀ i, allowed i → ∀ k, 0 < k → R i k ≤ M)
    {δ : ℚ} (hδ : 0 < δ)
    (compare : ∃ f : I × ℕ × QCode →. Bool, Partrec f ∧
      ∀ i, allowed i → ∀ k, 0 < k → ∀ q,
        ∃ b ∈ f (i, k, q), (b = true ↔ (q.val : ℝ) < Real.exp ((scale (i,k) : ℝ) * R i k))) :
    ∃ f : I × ℕ →. QCode, Partrec f ∧
      ∀ i, allowed i → ∀ n, ∃ q ∈ f (i, n), |(q.val : ℝ) - cappedRate R i n| ≤ (δ : ℝ) := by
  obtain ⟨oracle, hc, hcompare⟩ := compare
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨L, hL⟩ := exists_nat_gt (M / (δ : ℝ))
  have htop : M < (L : ℝ) * δ := (div_lt_iff₀ hδr).mp hL
  have grid_exists (j : Fin (L + 1)) :
      ∃ q : QCode, Real.exp ((j.val : ℝ) * δ) < (q.val : ℝ) ∧
        (q.val : ℝ) < Real.exp (((j.val : ℝ) + 1) * δ) := by
    obtain ⟨q, hleft, hright⟩ := exists_rat_btwn
      (Real.exp_lt_exp.mpr
        (show (j.val : ℝ) * δ < ((j.val : ℝ) + 1) * δ by linarith))
    obtain ⟨v, rfl⟩ := QCode.surjective_val q
    exact ⟨v, hleft, hright⟩
  choose grid hgrid using grid_exists
  let table : List QCode := List.ofFn grid
  let base (j : ℕ) : QCode := table[j]?.getD (1, 0, 0)
  have hbase : Computable base :=
    (Computable.list_getElem?.comp (Computable.const table) Computable.id).option_getD
      (Computable.const (1, 0, 0))
  have hb (j : ℕ) (hj : j ≤ L) :
      0 < (base j).val ∧ (j : ℝ) * δ < Real.log ((base j).val : ℝ) ∧
        Real.log ((base j).val : ℝ) < ((j : ℝ) + 1) * δ := by
    have e : base j = grid ⟨j, by omega⟩ := by
      simp only [base, table, List.getElem?_ofFn, dite_eq_left (Nat.lt_succ_of_le hj),
        Option.getD_some]
    obtain ⟨hl, hu⟩ := hgrid ⟨j, by omega⟩
    rw [e]
    have hp := (Real.exp_pos _).trans hl
    have lower := (Real.log_lt_log_iff (Real.exp_pos _) hp).mpr hl
    have higher := (Real.log_lt_log_iff hp (Real.exp_pos _)).mpr hu
    exact ⟨by exact_mod_cast hp, by simpa only [Real.log_exp] using lower,
      by simpa only [Real.log_exp] using higher⟩
  obtain ⟨step, hstep⟩ := QCode.surjective_val δ
  let answer (j : ℕ) : QCode := QCode.mul (j, 0, 0) step
  have hanswer : Computable answer :=
    QCode.mul_comp.comp (Computable.id.pair (Computable.const (0, 0))) (Computable.const step)
  have answer_val (j : ℕ) : ((answer j).val : ℝ) = (j : ℝ) * δ := by
    change ((QCode.mul (j, 0, 0) step).val : ℝ) = _
    rw [QCode.val_mul, hstep, Rat.cast_mul]
    norm_num [QCode.val]
  let test (a : I × ℕ) (k : ℕ) : Part Bool :=
    (oracle (a.1, k, QCode.npow (base a.2) (scale (a.1,k)))).map (! ·)
  have htest : Partrec₂ test := by
    have inputs : Computable (fun t : (I × ℕ) × ℕ => (t.1.1, t.2)) :=
      (Computable.fst.comp Computable.fst).pair Computable.snd
    have power : Computable (fun t : (I × ℕ) × ℕ =>
        QCode.npow (base t.1.2) (scale (t.1.1,t.2))) :=
      QCode.npow_comp.comp (hbase.comp (Computable.snd.comp Computable.fst)) (hscale.comp inputs)
    exact ((hc.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair power))).map
      (Primrec.not.to_comp.comp Computable.snd).to₂).to₂
  let find (a : I × ℕ) (j : ℕ) : Part Bool := positiveAll test (a.1, j) (a.2 + 1)
  have hfind : Partrec₂ find :=
    (positiveAll_partrec htest).comp
      ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))
  refine ⟨fun a => (Nat.rfind (find a)).map answer,
    (Partrec.rfind hfind).map (hanswer.comp Computable.snd).to₂, ?_⟩
  intro i hi n
  have spec (j : ℕ) (hj : j ≤ L) :
      ∃ b ∈ find (i,n) j, (b = true ↔ cappedRate R i n ≤ Real.log ((base j).val : ℝ)) := by
    have hbasepos : (0 : ℝ) < (base j).val := by exact_mod_cast (hb j hj).1
    have single (k : ℕ) (hk : 0 < k) :
        ∃ b ∈ test (i,j) k, (b = true ↔ R i k ≤ Real.log ((base j).val : ℝ)) := by
      let m := scale (i,k)
      obtain ⟨b, hmem, hspec⟩ := hcompare i hi k hk (QCode.npow (base j) m)
      refine ⟨!b, (Part.mem_map_iff _).mpr ⟨b, hmem, rfl⟩, ?_⟩
      have hlt : (((QCode.npow (base j) m).val : ℚ) : ℝ) < Real.exp ((m : ℝ) * R i k) ↔
          Real.log ((base j).val : ℝ) < R i k := by
        rw [QCode.npow_val, Rat.cast_pow, Real.exp_nat_mul,
          pow_lt_pow_iff_left₀ hbasepos.le (Real.exp_pos _).le (hpos i hi k hk).ne',
          ← Real.log_lt_log_iff hbasepos (Real.exp_pos _), Real.log_exp]
      rw [hlt] at hspec
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hspec, not_lt]
    obtain ⟨b, hmem, hspec⟩ := positiveAll_spec single (n + 1)
    refine ⟨b, hmem, hspec.trans ?_⟩
    constructor
    · intro h
      by_contra! hlt
      obtain ⟨k, hk, hkn, hr⟩ := (lt_cappedRate_iff n).mp hlt
      exact (not_lt.mpr (h k hk hkn)) hr
    · intro h k hk hkn
      by_contra! hlt
      exact (not_lt.mpr h) ((lt_cappedRate_iff n).mpr ⟨k, hk, hkn, hlt⟩)
  have top_true : true ∈ find (i,n) L := by
    obtain ⟨b, hmem, hspec⟩ := spec L le_rfl
    have hle := (cappedRate_le (upper i hi) n).trans
      (htop.trans (hb L le_rfl).2.1).le
    simpa only [hspec.mpr hle] using hmem
  have hdom : (Nat.rfind (find (i,n))).Dom := Nat.rfind_dom.mpr
    ⟨L, top_true, fun {j} hj => by
      obtain ⟨b, hm, _⟩ := spec j hj.le
      exact hm.1⟩
  obtain ⟨j, hj⟩ := Part.dom_iff_mem.mp hdom
  have hjL : j ≤ L := by
    by_contra! h
    exact Bool.false_ne_true (Part.mem_unique (Nat.rfind_min hj h) top_true)
  obtain ⟨b, hmem, hspec⟩ := spec j hjL
  have hiUpper := (hspec.mp (Part.mem_unique hmem (Nat.rfind_spec hj))).trans
    (hb j hjL).2.2.le
  refine ⟨answer j, (Part.mem_map_iff _).mpr ⟨j, hj, rfl⟩, ?_⟩
  rw [answer_val, abs_le]
  constructor
  · linarith only [hiUpper]
  · cases j with
    | zero =>
      have h := cappedRate_nonneg (nonneg i hi) n
      simp only [Nat.cast_zero, zero_mul]
      linarith
    | succ j =>
      have hjlt : j < j + 1 := Nat.lt_succ_self j
      obtain ⟨a, ha, haspec⟩ := spec j (hjlt.le.trans hjL)
      have hlo : Real.log ((base j).val : ℝ) < cappedRate R i n := by
        refine lt_of_not_ge (fun h => ?_)
        exact Bool.false_ne_true ((Part.mem_unique ha (Nat.rfind_min hj hjlt)).symm.trans
          (haspec.mpr h))
      have hlo' := (hb j (hjlt.le.trans hjL)).2.1.trans hlo
      push_cast
      linarith only [hlo']

end HaltingGap

/-- Rational comparisons against the maximum determinant ratio. The oracle
can diverge outside the promise and is queried only at positive lengths. -/
def HasDetRatioComparator (allowed : Input → Prop) : Prop :=
  ∃ f : Input × ℕ × QCode →. Bool, Partrec f ∧
    ∀ i, allowed i → ∀ k, 0 < k → ∀ q, ∃ b ∈ f (i,k,q),
      (b = true ↔ ∃ S₁ S₂ : Matrix (Fin (i.channel.d*k)) (Fin (i.channel.d*k)) ℝ,
        S₁.PosSemidef ∧ S₂.PosSemidef ∧
        S₁.trace ≤ (i.channel.d : ℝ) * k / 2 ∧ S₂.trace ≤ (i.channel.d : ℝ) * k / 2 ∧
        (q.val : ℝ) < i.channel.detRatio k S₁ S₂)

private theorem gaussianK_nonneg (H : Channel) (k : ℕ) : 0 ≤ H.gaussianK k := by
  apply H.gaussianRate_le_gaussianK
  refine ⟨0, 0, .zero, .zero, ?_, ?_, ?_⟩
  · rw [Matrix.trace_zero]
    positivity
  · rw [Matrix.trace_zero]
    positivity
  · simp [Channel.gaussianRate, Channel.detRatio, Channel.transfer]

/-- At fixed precision the Gaussian caps are partially computable on the
promise, given rational determinant-ratio comparisons and a uniform rate bound. -/
theorem gaussian_capped_approximation {allowed : Input → Prop} {M : ℝ}
    (hd : ∀ i, allowed i → 0 < i.channel.d)
    (upper : ∀ i, allowed i → ∀ k, 0 < k → i.channel.gaussianK k ≤ M)
    {δ : ℚ} (hδ : 0 < δ) (compare : HasDetRatioComparator allowed) :
    ∃ f : Input × ℕ →. QCode, Partrec f ∧
      ∀ i, allowed i → ∀ n, ∃ q ∈ f (i,n),
        |(q.val : ℝ) - HaltingGap.cappedRate (fun a k => a.channel.gaussianK k) i n| ≤ (δ : ℝ) := by
  let scale (t : Input × ℕ) : ℕ := 2 * t.1.1 * t.2
  have hscale : Computable scale := Primrec.to_comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  apply HaltingGap.capped_approximation_of_exp_comparator allowed _ scale hscale
    (fun i hi k hk => Nat.mul_pos (Nat.mul_pos (by decide) (hd i hi)) hk)
    (fun i _ => gaussianK_nonneg i.channel 1) upper hδ
  obtain ⟨f, hf, hcmp⟩ := compare
  refine ⟨f, hf, fun i hi k hk q => ?_⟩
  obtain ⟨b, hb, hs⟩ := hcmp i hi k hk q
  refine ⟨b, hb, hs.trans ?_⟩
  have h := i.channel.max_detRatio (hd i hi) hk
  have he : (scale (i,k) : ℝ) = 2 * (i.channel.d : ℝ) * k := by
    simp [scale]
  rw [he]
  constructor
  · rintro ⟨S₁, S₂, h₁, h₂, t₁, t₂, hq⟩
    exact hq.trans_le (h.2 ⟨S₁, S₂, h₁, h₂, t₁, t₂, rfl⟩)
  · intro hq
    obtain ⟨S₁, S₂, h₁, h₂, t₁, t₂, heq⟩ := h.1
    exact ⟨S₁, S₂, h₁, h₂, t₁, t₂, heq ▸ hq⟩

section UniformBound

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private noncomputable def column {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => A i j)

private theorem transpose_mul_trace {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (B * Bᵀ).trace = ∑ j, ‖column B j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    EuclideanSpace.real_norm_sq_eq, column]
  rw [Finset.sum_comm]
  simp [pow_two]

private theorem column_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    column (A * B) j = (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ column B j) := by
  ext i
  rfl

private theorem trace_transfer_le {n : ℕ} {A S : Matrix (Fin n) (Fin n) ℝ}
    (hA : ‖A‖ ≤ 2) (hS : S.PosSemidef) :
    (A * S * Aᵀ).trace ≤ 4 * S.trace := by
  let B := CFC.sqrt S
  have hB : B * Bᵀ = S := Channel.sqrt_mul_transpose_sqrt hS
  have h : (A * B) * (A * B)ᵀ = A * S * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc A B, ← Matrix.mul_assoc B Bᵀ Aᵀ,
      hB, Matrix.mul_assoc A S Aᵀ]
  rw [← h, ← hB, transpose_mul_trace, transpose_mul_trace, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hnorm := (A.l2_opNorm_mulVec (column B j)).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [column_mul]
  calc
    _ ≤ (2 * ‖column B j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by ring

/-- All four links have operator norm at most two, also after repetition.
The covariance trace constraint then bounds the normalized Gaussian rate by
four at every positive word length. -/
theorem gaussianK_le_four_of_family {alphabet : Finset ℚ} {w : ℕ}
    {fixed : ∀ d : ℕ, Fin d → ℚ} {c : ℚ} {i : Input}
    (hi : Family alphabet w fixed c i) {k : ℕ} (hk : 0 < k) :
    i.channel.gaussianK k ≤ 4 := by
  let H := i.channel
  have hnorm (a : Fin 4) : ‖H.lift k (H.link a)‖ ≤ 2 :=
    (H.lift_norm_le k (H.link a)).trans (hi.op_norm_le a)
  obtain ⟨S, T, hS, hT, tS, tT, he⟩ := H.gaussianK_mem k
  let A := H.transfer k H.h11 S
  let B := H.transfer k H.h12 T
  let C := H.transfer k H.h21 S
  let D := H.transfer k H.h22 T
  have hA : A.PosSemidef := H.transfer_psd _ hS
  have hB : B.PosSemidef := H.transfer_psd _ hT
  have hC : C.PosSemidef := H.transfer_psd _ hS
  have hD : D.PosSemidef := H.transfer_psd _ hT
  have h₁ : A.trace ≤ 4 * S.trace := trace_transfer_le (hnorm 0) hS
  have h₂ : B.trace ≤ 4 * T.trace := trace_transfer_le (hnorm 1) hT
  have h₃ : C.trace ≤ 4 * S.trace := trace_transfer_le (hnorm 2) hS
  have h₄ : D.trace ≤ 4 * T.trace := trace_transfer_le (hnorm 3) hT
  have hAB : 0 < (1 + (A + B)).det := one_pos.trans_le (Channel.det_noise_ge_one (hA.add hB))
  have hCD : 0 < (1 + (C + D)).det := one_pos.trans_le (Channel.det_noise_ge_one (hC.add hD))
  have hBC : 1 ≤ (1 + B).det * (1 + C).det :=
    one_le_mul_of_one_le_of_one_le (Channel.det_noise_ge_one hB) (Channel.det_noise_ge_one hC)
  change H.gaussianK k ≤ 4
  rw [he, Channel.gaussianRate, div_le_iff₀ (H.normalization_pos hi.dim_pos hk)]
  change Real.log (((1 + A + B).det * (1 + C + D).det) /
    ((1 + B).det * (1 + C).det)) ≤ _
  rw [add_assoc 1 A B, add_assoc 1 C D,
    Real.log_div (mul_pos hAB hCD).ne' (one_pos.trans_le hBC).ne', Real.log_mul hAB.ne' hCD.ne']
  have hu := add_le_add (Channel.log_det_noise_le_trace (hA.add hB))
    (Channel.log_det_noise_le_trace (hC.add hD))
  rw [Matrix.trace_add, Matrix.trace_add] at hu
  linarith only [hu, h₁, h₂, h₃, h₄, tS, tT, Real.log_nonneg hBC]

/-- The length obstruction for the promised family requires only rational
determinant-ratio comparisons on that family. -/
theorem no_length_bound_of_determinants {alphabet : Finset ℚ} {w : ℕ}
    {fixed : ∀ d : ℕ, Fin d → ℚ} {c : ℚ}
    {x : Nat.Partrec.Code → Input} {r : Nat.Partrec.Code → QCode} {η : ℚ}
    (h : HaltingGap (fun i : Input => i.channel.gaussian) (Family alphabet w fixed c) x r η)
    (compare : HasDetRatioComparator (Family alphabet w fixed c)) :
    ¬ HaltingGap.HasLengthBound (Family alphabet w fixed c)
      (fun i => i.channel.gaussian) (fun i k => i.channel.gaussianK k) (η / 2) := by
  refine h.no_length_bound_of_approximation (fun i _ k hk => i.channel.gaussianK_le_gaussian hk) ?_
  exact gaussian_capped_approximation (fun _ hi => hi.dim_pos)
    (fun _ hi _ hk => gaussianK_le_four_of_family hi hk) (div_pos h.pos (by norm_num)) compare

end UniformBound

end Capacity
