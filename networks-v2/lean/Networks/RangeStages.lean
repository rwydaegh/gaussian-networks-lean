import Networks.RangeProgram

/-! Computable rational points that approximate the fixed heights. -/

namespace Networks.Range

open Capacity
open Nat.Partrec (Code)

private theorem powTwo_comp : Computable (fun k : ℕ => (2 : ℕ) ^ k) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (n : ℕ) => n * 2) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)
  apply (Primrec.nat_rec₁ 1 hstep).to_comp.of_eq
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.rec 1 (fun _ n => n * 2) k * 2 = 2 ^ (k + 1)
    rw [Nat.pow_succ, ih]

/-- The selected program index can be found by testing successive powers of two. -/
theorem programIndex_comp : Computable programIndex := by
  let test (p : ℕ × ℕ) : Bool :=
    ((p.1 == 0) && (p.2 == 0)) ||
      (!(p.1 == 0) && ((p.1 % (2 ^ p.2)) == 0) && !((p.1 % (2 ^ (p.2 + 1))) == 0))
  have heq0 : Computable (fun n : ℕ => n == 0) :=
    (Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp
  have hmod : Computable₂ (fun h k : ℕ => h % (2 ^ k)) :=
    Computable₂.mk (Primrec.nat_mod.to_comp.comp Computable.fst (powTwo_comp.comp Computable.snd))
  have hmodNext : Computable (fun p : ℕ × ℕ => p.1 % (2 ^ (p.2 + 1))) :=
    hmod.comp Computable.fst (Computable.succ.comp Computable.snd)
  have hfst : Computable (fun p : ℕ × ℕ => p.1 == 0) := heq0.comp Computable.fst
  have htest : Computable test :=
    Primrec.or.to_comp.comp
      (Primrec.and.to_comp.comp hfst (heq0.comp Computable.snd))
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hfst) (heq0.comp hmod))
        (Primrec.not.to_comp.comp (heq0.comp hmodNext)))
  have spec (h k : ℕ) : test (h, k) = true ↔ k = programIndex h := by
    by_cases hz : h = 0
    · simp [test, hz, programIndex]
    · have hdiv (e : ℕ) : h % (2 ^ e) = 0 ↔ e ≤ h.factorization 2 :=
        Nat.dvd_iff_mod_eq_zero.symm.trans (Nat.prime_two.pow_dvd_iff_le_factorization hz)
      simp [test, hz, hdiv, programIndex]
      omega
  have hpred : ComputablePred (fun p : ℕ × ℕ => test p = true) :=
    ComputablePred.computable_iff.2 ⟨test, htest, rfl⟩
  have hex (h : ℕ) : ∃ k, test (h, k) = true := ⟨programIndex h, (spec h _).2 rfl⟩
  exact (Computable.find hpred hex).of_eq fun h => (spec h _).1 (Nat.find_spec (hex h))

private def zero : QCode := (0, 0, 0)
private def one : QCode := (1, 0, 0)

@[simp] private theorem zero_val : zero.val = 0 := by norm_num [zero, QCode.val]
@[simp] private theorem one_val : one.val = 1 := by norm_num [one, QCode.val]

private def clipCode (q : QCode) : QCode :=
  bif decide (q.val < zero.val) then zero else bif decide (one.val < q.val) then one else q

private theorem clipCode_comp : Computable clipCode :=
  Computable.cond (QCode.lt_comp.comp Computable.id (Computable.const zero))
    (Computable.const zero)
    (Computable.cond (QCode.lt_comp.comp (Computable.const one) Computable.id)
      (Computable.const one) Computable.id)

private theorem clipCode_val (q : QCode) : (clipCode q).val = clipOutput q.val := by
  by_cases hlo : q.val < 0
  · simp [clipCode, clipOutput, hlo, max_eq_left (le_trans (min_le_right _ _) hlo.le)]
  by_cases hhi : 1 < q.val
  · simp [clipCode, clipOutput, hlo, hhi, min_eq_left hhi.le]
  simp [clipCode, clipOutput, hlo, hhi, min_eq_right (not_lt.mp hhi), max_eq_right (not_lt.mp hlo)]

/-- A rational lower bound at `(h,j)`. Run slot `k` for `t` steps and return zero
if it has yet to emit an output. -/
def stageHeight (p : ℕ × ℕ × QCode × ℕ) : QCode :=
  ((Code.evaln p.2.2.2 (program p.1) (Encodable.encode (p.1, p.2.1, p.2.2.1))).map
    fun n => clipCode (Denumerable.ofNat QCode n)).getD zero

theorem stageHeight_comp : Computable stageHeight := by
  let I := ℕ × ℕ × QCode × ℕ
  have h₁ : Computable (fun p : I => p.1) := Computable.fst
  have h₂ : Computable (fun p : I => p.2.1) := Computable.fst.comp Computable.snd
  have hk : Computable (fun p : I => p.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable (fun p : I => p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hc : Computable (fun p : I => program p.1) :=
    (Computable.ofNat Code).comp (programIndex_comp.comp h₁)
  have hr : Computable (fun p : I => Encodable.encode (p.1, p.2.1, p.2.2.1)) :=
    Computable.encode.comp (h₁.pair (h₂.pair hk))
  have heval := Code.primrec_evaln.to_comp.comp ((ht.pair hc).pair hr)
  exact (heval.option_map ((clipCode_comp.comp (Computable.ofNat QCode)).comp Computable.snd).to₂
    ).option_getD (Computable.const zero)

private theorem stageHeight_spec (h j : ℕ) (z : ℚ) :
    (∃ (k : QCode) (t : ℕ), (stageHeight (h, j, k, t)).val = z) ↔
      z = 0 ∨ ∃ q, programOutputs (program h) h j q ∧ clipOutput q = z := by
  constructor
  · rintro ⟨k, t, hz⟩
    cases he : Code.evaln t (program h) (Encodable.encode (h, j, k)) with
    | none =>
      exact Or.inl (by simpa only [stageHeight, he, Option.map_none, Option.getD_none, zero_val]
        using hz.symm)
    | some n =>
      have hn : n ∈ Code.evaln t (program h) (Encodable.encode (h, j, k)) := he
      exact Or.inr ⟨_, ⟨k, n, Code.evaln_sound hn, rfl⟩, by
        simpa only [stageHeight, he, Option.map_some, Option.getD_some, clipCode_val] using hz⟩
  · rintro (rfl | ⟨q, ⟨k, n, hn, rfl⟩, hz⟩)
    · exact ⟨zero, 0, by simp [stageHeight, Code.evaln]⟩
    · obtain ⟨t, ht⟩ := Code.evaln_complete.mp hn
      have he : Code.evaln t (program h) (Encodable.encode (h, j, k)) = some n := ht
      exact ⟨k, t, by simpa only [stageHeight, he, Option.map_some, Option.getD_some, clipCode_val] using hz⟩

/-- The bounded evaluations enumerate rational lower bounds with the exact selected height
as their supremum. -/
theorem height_eq_sSup_stageHeight (h j : ℕ) :
    height h j = sSup (Set.range fun s : QCode × ℕ => ((stageHeight (h, j, s.1, s.2)).val : ℝ)) := by
  unfold height targetHeight
  congr 1
  ext x
  constructor
  · rintro (rfl | ⟨z, _, _, hp, rfl⟩)
    · exact ⟨(zero, 0), by simp [stageHeight, Code.evaln]⟩
    · obtain ⟨k, t, hkt⟩ := (stageHeight_spec h j z).2 (Or.inr hp)
      exact ⟨(k, t), congrArg Rat.cast hkt⟩
  · rintro ⟨⟨k, t⟩, rfl⟩
    rcases (stageHeight_spec h j _).1 ⟨k, t, rfl⟩ with hz | ⟨q, hq, hz⟩
    · left
      change ((stageHeight (h, j, k, t)).val : ℝ) = 0
      exact_mod_cast hz
    · right
      refine ⟨_, ?_, ?_, ⟨q, hq, hz⟩, rfl⟩
      · rw [← hz]
        exact le_max_left _ _
      · rw [← hz]
        exact max_le zero_le_one (min_le_left _ _)

end Networks.Range
