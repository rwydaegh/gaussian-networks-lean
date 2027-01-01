import Networks.ICSumFinite
import Networks.ICSumUniformBase
import Networks.EnumSearchUnits

/-! Running maxima of certified rational rates, in nats and bits. -/

noncomputable section

namespace Networks.ICSum

open Capacity Filter
open scoped Topology

theorem Effective.enumerate {ι : Type} [Fintype ι] {H : ScalarIC ι} (he : Effective H)
    (hpow : ∀ i, H.power i = 1) (u : ℝ) (hu : u = 1 ∨ u = Real.log 2) :
    H.sumCapacity = H.averageSumCapacity ∧ 0 ≤ H.sumCapacity / u ∧ LeftCE (H.sumCapacity / u) := by
  obtain ⟨α,_,⟨b⟩⟩ := he
  have heq := b.capacities hpow
  have hC := ScalarIC.DirectBound.nonneg H.directBound
  have hn := Enum.leftCE_of_sum_certificates (Fintype.card ι)
    b.valid_comp b.m_comp b.n_comp b.t_comp hC (b.sound_bound hpow)
    (fun _ _ hlt => b.cofinal hpow (hlt.trans_eq heq))
  refine ⟨heq,?_⟩
  rcases hu with rfl | rfl
  · rw [div_one]
    exact ⟨hC,hn.1⟩
  · exact ⟨div_nonneg hC (Real.log_pos (by norm_num : (1:ℝ) < 2)).le,hn.2⟩

/-- All rational gain matrices, including matrices with negative entries,
have a finite input representation with the given number of users. -/
theorem encode {k : ℕ} (g : Fin k → Fin k → ℚ) :
    ∃ rows : List (List QCode), channel (k,rows) = ScalarIC.unit g := by
  let code (i j : Fin k) := (QCode.surjective_val (g i j)).choose
  refine ⟨List.ofFn (fun i => List.ofFn (code i)),?_⟩
  unfold channel
  apply congrArg ScalarIC.unit
  funext i j
  change (((List.ofFn (fun i => List.ofFn (code i))).getI i.val).getI j.val).val = g i j
  have hi : (List.ofFn (fun i => List.ofFn (code i))).getI i.val = List.ofFn (code i) := by
    rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]
  rw [hi]
  rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]
  exact (QCode.surjective_val (g i j)).choose_spec

namespace Family

variable {α : Type} [Primcodable α] (b : Family α)

def bits : Input × ℕ → QCode :=
  Enum.certificateStream (fun x : Input × α => (b.book x.1).valid x.2)
    (fun x => x.1.1) (fun x => (b.book x.1).m x.2) (fun x => (b.book x.1).n x.2)
    (fun x => (b.book x.1).t x.2)

theorem bits_comp : Computable b.bits :=
  Enum.certificateStream_comp b.valid_comp (Computable.fst.comp Computable.fst)
    b.m_comp b.n_comp b.t_comp

theorem bits_at (p : Input) : Enum.StreamAt b.bits p ((channel p).sumCapacity / Real.log 2) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := ScalarIC.DirectBound.nonneg (channel p).directBound
  have hu : ∀ i, (channel p).power i = 1 := fun _ => rfl
  refine ⟨Enum.certificateStream_mono _ _ _ _ _ p,?_⟩
  unfold bits
  apply Enum.certificateStream_isLUB p (div_nonneg hc h₂.le)
  · intro a ha
    have h := (b.book p).sound_bound hu a ha
    rw [Certificate.rate, Fintype.card_fin] at h
    exact div_le_div_of_nonneg_right h h₂.le
  · intro y _ hy
    obtain ⟨a,ha,hy'⟩ := (b.book p).cofinal hu
      (((lt_div_iff₀ h₂).mp hy).trans_eq ((b.book p).capacities hu))
    rw [Certificate.rate, Fintype.card_fin] at hy'
    exact ⟨a,ha,(lt_div_iff₀ h₂).mpr hy'⟩

end Family
/-- A nonnegative computable lower name at every matrix, with one algorithm
for all user counts. The peak and mean-power sums are the same. -/
theorem EffectiveFamily.streams (he : EffectiveFamily) :
    ∃ (nats bits : Input × ℕ → QCode), Computable nats ∧ Computable bits ∧
      ∀ p : Input, (channel p).sumCapacity = (channel p).averageSumCapacity ∧
        Enum.StreamAt nats p (channel p).sumCapacity ∧
        Enum.StreamAt bits p ((channel p).sumCapacity / Real.log 2) ∧
        ∀ j, 0 ≤ (nats (p,j)).val ∧ 0 ≤ (bits (p,j)).val := by
  obtain ⟨α,_,⟨b⟩⟩ := he
  obtain ⟨f,hf,hs⟩ := Enum.uniform_nats_of_bits b.bits_comp
  let clip (q : QCode) : QCode := cond (decide (q.val < QCode.val (0,0,0))) (0,0,0) q
  have hc : Computable clip :=
    Computable.cond (QCode.lt_comp.comp Computable.id (Computable.const (0,0,0)))
      (Computable.const (0,0,0)) Computable.id
  have hv (q : QCode) : ((clip q).val : ℝ) = max (q.val : ℝ) 0 := by
    have hz : QCode.val (0,0,0) = 0 := by norm_num [QCode.val]
    by_cases h : q.val < 0
    · simp [clip,hz,h,max_eq_right (show (q.val : ℝ) ≤ 0 by exact_mod_cast h.le)]
    · simp [clip,hz,h,max_eq_left (show (0 : ℝ) ≤ q.val by exact_mod_cast le_of_not_gt h)]
  refine ⟨fun x => clip (f x),b.bits,hc.comp hf,b.bits_comp,fun p => ?_⟩
  have hC := ScalarIC.DirectBound.nonneg (channel p).directBound
  have hf' := hs p _ hC (b.bits_at p)
  have hm : Monotone fun j => ((clip (f (p,j))).val : ℝ) := by
    intro i j hij
    simp only [hv]
    exact max_le_max (hf'.1 hij) le_rfl
  have ht := hf'.tendsto.max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_left hC] at ht
  refine ⟨(b.book p).capacities (fun _ => rfl),
    ⟨hm,isLUB_of_tendsto_atTop hm
      (ht.congr' (Eventually.of_forall (fun j => (hv _).symm)))⟩,b.bits_at p,fun j => ?_⟩
  constructor
  · rw [← Rat.cast_nonneg (K := ℝ),hv]
    exact le_max_right _ _
  · have hz : ((b.bits (p,0)).val : ℝ) = 0 := Enum.certificateStream_zero _ _ _ _ _ p
    have h := (b.bits_at p).1 (Nat.zero_le j)
    simp only [hz] at h
    exact_mod_cast h

end Networks.ICSum
