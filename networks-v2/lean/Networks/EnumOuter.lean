import Networks.EnumOuterPack
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
For any inner alphabet and any exceptional event conditional on an outer
word, small mean exceptional probability implies a large deterministic code
with small exceptional probability at every transmitted word. The ball bound
loses one bit per inner block and expurgation loses one bit in total.
-/
noncomputable section

namespace Networks.Enum

open Finset MeasureTheory

variable {M : Type} [Fintype M] [Nonempty M] {B : ℕ}

private theorem half_good (f : M → ℝ) {ε : ℝ} (hε : 0 < ε) (hf : ∀ x, 0 ≤ f x)
    (hmean : (∑ x, f x) / (Fintype.card M : ℝ) ≤ ε / 2) :
    Fintype.card M ≤ 2 * (univ.filter (fun x => f x ≤ ε)).card := by
  let good := univ.filter (fun x => f x ≤ ε)
  let bad := univ.filter (fun x => ¬ f x ≤ ε)
  have hc : good.card + bad.card = Fintype.card M := by
    simpa [good, bad] using card_filter_add_card_filter_not
      (s := (univ : Finset M)) (fun x => f x ≤ ε)
  have hb : (bad.card : ℝ) * ε ≤ ε / 2 * (Fintype.card M : ℝ) := calc
    _ = ∑ _x ∈ bad, ε := by simp
    _ ≤ ∑ x ∈ bad, f x :=
      sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x
    _ ≤ _ := (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := M))).mp hmean
  have hb' : (bad.card : ℝ) * 2 ≤ Fintype.card M := by
    apply le_of_mul_le_mul_right _ hε
    linarith
  have hb'' : bad.card * 2 ≤ Fintype.card M := by exact_mod_cast hb'
  change Fintype.card M ≤ 2 * good.card
  omega

variable [DecidableEq M]

omit [Fintype M] [Nonempty M] in
private theorem decoder_of_sep {c : Finset (Fin B → M)} (hc : c.Nonempty)
    {t : ℝ} (ht : 0 ≤ t)
    (hs : (c : Set (Fin B → M)).Pairwise
      (fun x y => ⌊2 * t * (B : ℝ)⌋₊ < hammingDist x y)) :
    ∃ d : (Fin B → M) → ↥c, ∀ (a : ↥c) (y : Fin B → M),
      (hammingDist y a.1 : ℝ) ≤ t * B → d y = a := by
  classical
  let close (y : Fin B → M) (a : ↥c) := (hammingDist y a.1 : ℝ) ≤ t * B
  let d (y : Fin B → M) : ↥c :=
    if h : ∃ a : ↥c, close y a then h.choose else ⟨hc.choose, hc.choose_spec⟩
  refine ⟨d, ?_⟩
  intro a y hy
  have hex : ∃ a : ↥c, close y a := ⟨a, hy⟩
  have hd : (hammingDist y (d y).1 : ℝ) ≤ t * B := by
    change close y (d y)
    rw [show d y = hex.choose from dite_eq_left hex]
    exact hex.choose_spec
  apply Subtype.ext
  by_contra hne
  have hfar := hs (d y).property a.property hne
  have htri : (hammingDist (d y).1 a.1 : ℝ) ≤
      (hammingDist y (d y).1 : ℝ) + (hammingDist y a.1 : ℝ) := by
    exact_mod_cast hammingDist_triangle_left (d y).1 a.1 y
  exact hfar.not_ge ((Nat.le_floor_iff (by positivity : 0 ≤ 2 * t * (B : ℝ))).mpr
    (by linarith))

private theorem log_pack_bound {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t)
    (hp : q ^ B ≤ 2 * (k * (2 ^ B * q ^ ⌊2 * t * (B : ℝ)⌋₊))) :
    B * ((1 - 2 * t) * Real.log q - Real.log 2) - Real.log 2 ≤ Real.log k := by
  have hp' : (q : ℝ) ^ B ≤
      2 * (k * ((2 : ℝ) ^ B * (q : ℝ) ^ ⌊2 * t * (B : ℝ)⌋₊)) := by
    exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity) hp'
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hfloor := mul_le_mul_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ 2 * t * (B : ℝ)))
    (Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ q))
  linarith

/-- At each retained word the exceptional probability is at most `ε`.
All patterns of at most `t * B` erroneous inner estimates are corrected. -/
theorem outer_pack (f : (Fin B → M) → ℝ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hf : ∀ x, 0 ≤ f x)
    (hmean : (∑ x, f x) / (Fintype.card (Fin B → M) : ℝ) ≤ ε / 2) :
    ∃ C : OuterBook M B, (∀ a : ↥C.words, f a.1 ≤ ε) ∧
      (∀ (a : ↥C.words) (y : Fin B → M), (hammingDist y a.1 : ℝ) ≤ t * B → C.decode y = a) ∧
      B * ((1 - 2 * t) * Real.log (Fintype.card M) - Real.log 2) - Real.log 2 ≤
        Real.log (Fintype.card ↥C.words) := by
  let g := univ.filter (fun x => f x ≤ ε)
  have hg : Fintype.card (Fin B → M) ≤ 2 * g.card := half_good f hε hf hmean
  have hg' : g.Nonempty := card_pos.mp
    (by have := Fintype.card_pos (α := Fin B → M); omega)
  obtain ⟨c, hc, hsub, hsep, hsize⟩ := pack_good hg' ⌊2 * t * (B : ℝ)⌋₊
  obtain ⟨d, hd⟩ := decoder_of_sep hc ht hsep
  refine ⟨⟨c,hc,d⟩, fun a => (mem_filter.mp (hsub a.property)).2, hd, ?_⟩
  change _ ≤ Real.log (Fintype.card ↥c)
  rw [Fintype.card_coe]
  rw [Fintype.card_fun, Fintype.card_fin] at hg
  exact log_pack_bound Fintype.card_pos (card_pos.mpr hc) ht
    (hg.trans (Nat.mul_le_mul_left 2 hsize))

/-- The probability-law version of `outer_pack`. -/
theorem outer_pack_integral [MeasurableSpace M] [MeasurableSingletonClass M]
    (f : (Fin B → M) → ℝ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε)
    (hf : ∀ x, 0 ≤ f x)
    (hmean : (∫ x, f x ∂Letters.Fano.uniform (Fin B → M)) ≤ ε / 2) :
    ∃ C : OuterBook M B, (∀ a : ↥C.words, f a.1 ≤ ε) ∧
      (∀ (a : ↥C.words) (y : Fin B → M), (hammingDist y a.1 : ℝ) ≤ t * B → C.decode y = a) ∧
      B * ((1 - 2 * t) * Real.log (Fintype.card M) - Real.log 2) - Real.log 2 ≤
        Real.log (Fintype.card ↥C.words) := by
  rw [uniform_integral_eq_sum] at hmean
  exact outer_pack f ht hε hf hmean

end Networks.Enum
