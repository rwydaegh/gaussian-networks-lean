import Networks.ICSumUniform
import Networks.NoUniformNetwork

/-! No procedure can invert the lower names to recover a scalar interference
channel. Even a variable number of users and signed gains are allowed. -/

noncomputable section

namespace Networks.ICSum

open Capacity NoUniform
open Nat.Partrec (Code)

private def diagCode (p : Input) (i : ℕ) : QCode := (p.2.getI i).getI i

private theorem diag_comp : Computable₂ diagCode := by
  apply Computable₂.mk
  exact Primrec.list_getI.to_comp.comp
    (Primrec.list_getI.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
    Computable.snd

private def partialBound (p : Input) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r + magnitude (diagCode p i) ^
    2) n

private theorem partialBound_comp : Computable₂ partialBound := by
  have hm : Computable magnitude :=
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to_comp
  have h : Computable fun z : (Input × ℕ) × ℕ × ℕ =>
      magnitude (diagCode z.1.1 z.2.1) :=
    hm.comp (diag_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))
  unfold partialBound
  simp only [sq]
  exact Computable₂.mk (Computable.nat_rec (h := fun a : Input × ℕ => fun p : ℕ × ℕ =>
    p.2 + magnitude (diagCode a.1 p.1) * magnitude (diagCode a.1 p.1))
    Computable.snd (Computable.const 0) (Primrec.nat_add.to_comp.comp
      (Computable.snd.comp Computable.snd) (Primrec.nat_mul.to_comp.comp h h)).to₂)

private theorem partialBound_eq (p : Input) (n : ℕ) :
    partialBound p n = ∑ i : Fin n, magnitude (diagCode p i.val) ^ 2 := by
  induction n with
  | zero => simp [partialBound]
  | succ n ih =>
    change partialBound p n + magnitude (diagCode p n) ^ 2 = _
    rw [ih, Fin.sum_univ_castSucc]
    rfl

/-- Only the intended gain of each sender enters the bound. -/
private theorem sum_upper (p : Input) (u : ℝ) (hu : u = 1 ∨ u = Real.log 2) :
    (channel p).averageSumCapacity / u ≤ (partialBound p p.1 : ℝ) := by
  have hp : 0 < u := by rcases hu with rfl | rfl; exact one_pos; exact Real.log_pos (by norm_num)
  have hlo : (1:ℝ) ≤ 2 * u := by
    rcases hu with rfl | rfl
    · norm_num
    · have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith
  rw [partialBound_eq, Nat.cast_sum, div_le_iff₀ hp, Finset.sum_mul]
  refine csSup_le (Set.Nonempty.image _ ⟨_,(channel p).region_subset_averageRegion
    (channel p).zero_mem⟩) ?_
  rintro _ ⟨R,hR,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  refine (ScalarIC.DirectBound.rate_le (channel p).directBound hR i).trans ?_
  let q := diagCode p i.val
  change Real.log (1 + (q.val : ℝ)^2 * ((1 : ℚ) : ℝ)) / 2 ≤
    ((magnitude q ^ 2 : ℕ) : ℝ) * u
  rw [Rat.cast_one, mul_one, Nat.cast_pow]
  have hq := pow_le_pow_left₀ (abs_nonneg _) (magnitude_bound q) 2
  rw [sq_abs] at hq
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + (q.val : ℝ)^2 by positivity)
  have h := mul_le_mul_of_nonneg_left hlo (sq_nonneg (magnitude q : ℝ))
  linarith only [hq,hlog,h]

theorem no_inverse (u : ℝ) (hu : u = 1 ∨ u = Real.log 2) :
    ¬ ∃ build : ℕ →. Input, Partrec build ∧ ∀ (c : Code) (x : ℝ), 0 < x → Prints c x →
      ∃ p ∈ build (Encodable.encode c), (channel p).sumCapacity / u = x := by
  obtain ⟨_,_,_,_,hs⟩ := uniform_enumeration
  refine no_realizer (fun p => (channel p).sumCapacity / u)
    (fun p => partialBound p p.1) (partialBound_comp.comp Computable.id Computable.fst) ?_
  intro p
  rw [(hs p).1]
  exact sum_upper p u hu

end Networks.ICSum

#print axioms Networks.ICSum.no_inverse
