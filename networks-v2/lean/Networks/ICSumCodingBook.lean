import Networks.ICSumCodingShift
import Networks.BlockSpace
import Networks.EnumOuter

/-!
Repeat the inner interference code on the words of independent outer
Hamming codes. Senders have no feedback, so each sender can test its own
total energy before transmission. It sends zeros on an over-budget word.
Each receiver undoes its own coordinate shifts before outer decoding.
-/

noncomputable section

namespace Networks.ICSumCoding

open Letters.Channel Letters.Operational MeasureTheory
open scoped Classical

variable {ι : Type} {n B : ℕ} (H : ScalarIC ι) (u : ι → User n)
  (C : (i : ι) → Enum.OuterBook (u i).M B) (d : Fin B → ScalarIC.Messages u)

def assemble (i : ι) (a : ↥(C i).words) : Space (B * n) :=
  packBlock fun b => (u i).X (shift (u i).M (d b i) (a.val b))

def estimates (i : ι) (y : Space (B * n)) : Fin B → (u i).M :=
  fun b => (shift (u i).M (d b i)).symm ((u i).decode (splitBlock b y))

def concat (i : ι) : User (B * n) where
  M := ↥(C i).words
  X a := if ‖assemble u C d i a‖ ^ 2 ≤ ((B * n : ℕ) : ℝ) * (H.power i : ℝ)
    then assemble u C d i a else 0
  decode y := (C i).decode (estimates u d i y)
  measurable_decode := (C i).measurable_decode.comp
    (Measurable.of_eval fun b => (measurable_of_finite (shift (u i).M (d b i)).symm).comp
      ((u i).measurable_decode.comp (measurable_splitBlock b)))

theorem concat_energy (i : ι) : (concat H u C d i).energy (H.power i : ℝ) := by
  intro a
  change ‖if ‖assemble u C d i a‖ ^ 2 ≤ _ then assemble u C d i a else 0‖ ^ 2 ≤ _
  split_ifs with h
  · exact h
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast H.power_nonneg i)

variable (x : (i : ι) → ↥(C i).words)
  (z : Fin B → ι → Space n)

def observation [Fintype ι] (i : ι) : Space (B * n) :=
  H.signal (fun j => (concat H u C d j).X (x j)) i + packBlock (fun b => z b i)

theorem split_observation [Fintype ι]
    (hp : ∀ i, (∑ b, ‖(u i).X (shifted u C d x b i)‖ ^ 2) ≤
      (B : ℝ) * (n : ℝ) * (H.power i : ℝ)) (i : ι) (b : Fin B) :
    splitBlock b (observation H u C d x z i) =
      H.received u i (shifted u C d x b, z b) := by
  have hs (j : ι) : (concat H u C d j).X (x j) = assemble u C d j (x j) := by
    refine ite_eq_left ?_
    unfold assemble
    rw [norm_flatten_sq, Nat.cast_mul]
    exact hp j
  simp only [observation, ScalarIC.received, ScalarIC.signal, hs, assemble,
    map_add, map_sum, map_smul, splitBlock_packBlock]
  rfl

/-- All users decode correctly on every pattern of at most t B bad
inner blocks, provided none of the senders had to silence its word. -/
theorem concat_correct [Fintype ι] {t : ℝ}
    (hc : ∀ i (a : ↥(C i).words) (y : Fin B → (u i).M),
      (hammingDist y a.val : ℝ) ≤ t * B → (C i).decode y = a)
    (hp : ∀ i, (∑ b, ‖(u i).X (shifted u C d x b i)‖ ^ 2) ≤
      (B : ℝ) * (n : ℝ) * (H.power i : ℝ))
    (he : ((Finset.univ.filter fun b => ∃ j,
      (u j).decode (H.received u j (shifted u C d x b, z b)) ≠ shifted u C d x b j).card : ℝ)
      ≤ t * B) (i : ι) :
    (concat H u C d i).decode (observation H u C d x z i) = x i := by
  apply hc i (x i) (estimates u d i (observation H u C d x z i))
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) he
  intro b hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
  intro h
  apply (Finset.mem_filter.mp hb).2
  rw [estimates, split_observation H u C d x z hp i b, h]
  exact Equiv.symm_apply_apply _ _

/-- A fixed packing can be used at every sender. Only its shifts will
depend on the error and energy behavior of the joint inner code. -/
theorem books (B : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : (i : ι) → Enum.OuterBook (u i).M B,
      (∀ i (a : ↥(C i).words) (y : Fin B → (u i).M),
        (hammingDist y a.val : ℝ) ≤ t * B → (C i).decode y = a) ∧
      (∀ i, B * ((1 - 2 * t) * Real.log (Fintype.card (u i).M) - Real.log 2)
        - Real.log 2 ≤ Real.log (Fintype.card ↥(C i).words)) := by
  have h (i : ι) := Enum.outer_pack (fun _ : Fin B → (u i).M => (0 : ℝ)) ht
    zero_lt_one (fun _ => le_rfl) (by simp)
  choose c hc using h
  exact ⟨c, fun i => (hc i).2.1, fun i => (hc i).2.2⟩

private theorem rate_loss {L A ε : ℝ} (hn : 0 < n) (hB : 0 < B) (hε : 0 < ε)
    (hb : Real.log 2 / ε < (B : ℝ)) (h : (B : ℝ) * A - Real.log 2 ≤ L) :
    A / n - ε ≤ L / ((B : ℝ) * (n : ℝ)) := by
  have he := (div_lt_iff₀ hε).mp hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he' : Real.log 2 ≤ (B : ℝ) * ε * (n : ℝ) :=
    he.le.trans (le_mul_of_one_le_right (by positivity) hn')
  rw [le_div_iff₀ (by positivity), sub_mul, mul_left_comm (A / n), div_mul_cancel₀ _ (by positivity)]
  linarith

theorem concat_rate (hn : 0 < n) (hB : 0 < B) {ε t : ℝ} (hε : 0 < ε)
    (hb : Real.log 2 / ε < (B : ℝ))
    (hr : ∀ i, B * ((1 - 2 * t) * Real.log (Fintype.card (u i).M) - Real.log 2)
        - Real.log 2 ≤ Real.log (Fintype.card ↥(C i).words)) (i : ι) :
    max 0 (((1 - 2 * t) * Real.log (Fintype.card (u i).M) - Real.log 2) / n) - ε ≤
      (concat H u C d i).rate := by
  rw [← max_sub_sub_right]
  refine max_le ((sub_nonpos.mpr hε.le).trans (User.rate_nonneg _)) ?_
  rw [User.rate, Nat.cast_mul]
  exact rate_loss hn hB hε hb (hr i)

end Networks.ICSumCoding
