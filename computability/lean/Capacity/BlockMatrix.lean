import Capacity.PerturbUpper
import Capacity.Edges

/-! Block coordinates for the repeated projection game. -/

noncomputable section
namespace Capacity.Data
open Matrix

variable {l : ℕ} (g : Data l)

abbrev SiteMatrix (k : ℕ) := Matrix (Fin g.m × Fin k) (Fin g.m × Fin k) ℝ

/-- Site, within-site coordinate, and time, in the order used by the channel lift. -/
def siteIndex (k : ℕ) : Fin l × (Fin g.m × Fin k) ≃ Fin (l*g.m*k) :=
  (Equiv.prodAssoc (Fin l) (Fin g.m) (Fin k)).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

theorem siteIndex_apply (k : ℕ) (i : Fin l) (x : Fin g.m × Fin k) :
    g.siteIndex k (i,x) = finProdFinEquiv (finProdFinEquiv (i,x.1), x.2) := rfl

/-- The diagonal of (A), numbered from one. -/
def siteLevels (a : Fin (l*g.m)) : ℚ := ((finProdFinEquiv.symm a).1.val : ℚ) + 1

theorem siteLevels_gap (a b : Fin (l*g.m)) (h : g.siteLevels a ≠ g.siteLevels b) :
    1 ≤ (g.siteLevels a - g.siteLevels b)^2 := by
  let u : ℤ := (finProdFinEquiv.symm a).1.val
  let v : ℤ := (finProdFinEquiv.symm b).1.val
  have huv : u ≠ v := by
    intro he
    apply h
    have hc : (u : ℚ) = (v : ℚ) := by exact_mod_cast he
    simpa only [siteLevels, u, v, Int.cast_natCast] using congr_arg (fun x : ℚ => x + 1) hc
  have hi : 1 ≤ (u - v)^2 := by
    rcases lt_or_gt_of_ne huv with hh | hh
    · have hu : u - v ≤ -1 := by omega
      nlinarith [sq_nonneg (u - v + 1)]
    · have hu : 1 ≤ u - v := by omega
      nlinarith [sq_nonneg (u - v - 1)]
  have hr : (1 : ℚ) ≤ ((u : ℚ) - (v : ℚ))^2 := by exact_mod_cast hi
  simpa only [siteLevels, u, v, Int.cast_natCast, add_sub_add_right_eq_sub] using hr

def siteBlock (k : ℕ) (M : Sq (l*g.m*k)) (i j : Fin l) : g.SiteMatrix k :=
  fun x y => M (g.siteIndex k (i,x)) (g.siteIndex k (j,y))

def siteAssemble (k : ℕ) (Q : Fin l → g.SiteMatrix k) : Sq (l*g.m*k) :=
  fun a b => if ((g.siteIndex k).symm a).1 = ((g.siteIndex k).symm b).1 then
    Q ((g.siteIndex k).symm a).1 ((g.siteIndex k).symm a).2 ((g.siteIndex k).symm b).2
    else 0

@[simp] theorem siteAssemble_apply (k : ℕ) (Q : Fin l → g.SiteMatrix k)
    (i j : Fin l) (x y : Fin g.m × Fin k) :
    g.siteAssemble k Q (g.siteIndex k (i,x)) (g.siteIndex k (j,y)) =
      if i = j then Q i x y else 0 := by
  simp only [siteAssemble, Equiv.symm_apply_apply]

@[simp] theorem siteBlock_siteAssemble (k : ℕ) (Q : Fin l → g.SiteMatrix k)
    (i : Fin l) : g.siteBlock k (g.siteAssemble k Q) i i = Q i := by
  ext x y
  simp only [siteBlock, siteAssemble_apply, ↓reduceIte]

theorem trace_siteAssemble (k : ℕ) (Q : Fin l → g.SiteMatrix k) :
    (g.siteAssemble k Q).trace = ∑ i, (Q i).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
  simp only [diag_apply, siteAssemble_apply, ↓reduceIte, Matrix.trace]

theorem siteBlock_mul_assemble_left (k : ℕ) (M : Sq (l*g.m*k))
    (Q : Fin l → g.SiteMatrix k) (i j : Fin l) :
    g.siteBlock k (g.siteAssemble k Q * M) i j = Q i * g.siteBlock k M i j := by
  ext x y
  simp only [siteBlock, Matrix.mul_apply]
  rw [← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
  calc
    _ = ∑ a : Fin l, if i = a then ∑ w, Q i x w * M (g.siteIndex k (a,w))
          (g.siteIndex k (j,y)) else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : i = a <;> simp [siteAssemble_apply, h]
    _ = _ := by simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem siteBlock_mul_assemble_right (k : ℕ) (M : Sq (l*g.m*k))
    (Q : Fin l → g.SiteMatrix k) (i j : Fin l) :
    g.siteBlock k (M * g.siteAssemble k Q) i j = g.siteBlock k M i j * Q j := by
  ext x y
  simp only [siteBlock, Matrix.mul_apply]
  rw [← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
  calc
    _ = ∑ a : Fin l, if a = j then ∑ w, M (g.siteIndex k (i,x))
          (g.siteIndex k (a,w)) * Q a w y else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = j <;> simp [siteAssemble_apply, h]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem site_ext (k : ℕ) {M N : Sq (l*g.m*k)}
    (h : ∀ i j, g.siteBlock k M i j = g.siteBlock k N i j) : M = N := by
  ext a b
  obtain ⟨⟨i,x⟩, rfl⟩ := (g.siteIndex k).surjective a
  obtain ⟨⟨j,y⟩, rfl⟩ := (g.siteIndex k).surjective b
  exact congr_fun (congr_fun (h i j) x) y

private theorem siteAssemble_mul (k : ℕ) (P Q : Fin l → g.SiteMatrix k) :
    g.siteAssemble k P * g.siteAssemble k Q = g.siteAssemble k (fun i => P i * Q i) := by
  apply g.site_ext k
  intro i j
  rw [g.siteBlock_mul_assemble_left]
  by_cases h : i = j
  · subst j
    simp only [siteBlock_siteAssemble]
  · have off (U : Fin l → g.SiteMatrix k) : g.siteBlock k (g.siteAssemble k U) i j = 0 := by
      ext x y
      simp [siteBlock, siteAssemble_apply, h]
    rw [off, off, mul_zero]

private theorem siteAssemble_transpose (k : ℕ) (Q : Fin l → g.SiteMatrix k) :
    (g.siteAssemble k Q)ᵀ = g.siteAssemble k (fun i => (Q i)ᵀ) := by
  apply g.site_ext k
  intro i j
  ext x y
  by_cases h : i = j
  · subst j
    simp only [siteBlock, transpose_apply, siteAssemble_apply, ↓reduceIte]
  · simp [siteBlock, siteAssemble_apply, h, Ne.symm h]

theorem projection_siteAssemble_iff (k : ℕ) (Q : Fin l → g.SiteMatrix k) :
    Projection (g.siteAssemble k Q) ↔ ∀ i, (Q i)ᵀ = Q i ∧ Q i * Q i = Q i := by
  rw [Projection, g.siteAssemble_transpose, g.siteAssemble_mul]
  constructor
  · intro ⟨ht, hm⟩ i
    exact ⟨by simpa only [siteBlock_siteAssemble] using congr_arg (fun Z => g.siteBlock k Z i i) ht,
      by simpa only [siteBlock_siteAssemble] using congr_arg (fun Z => g.siteBlock k Z i i) hm⟩
  · intro h
    exact ⟨congr_arg (g.siteAssemble k) (funext fun i => (h i).1),
      congr_arg (g.siteAssemble k) (funext fun i => (h i).2)⟩

theorem commutes_siteLevels_iff (k : ℕ) (ha : g.A = diagonal g.siteLevels)
    (Q : Sq (l*g.m*k)) :
    g.lift k g.A * Q = Q * g.lift k g.A ↔
      Q = g.siteAssemble k (fun i => g.siteBlock k Q i i) := by
  let a : Fin (l*g.m*k) → ℝ := fun b =>
    (g.siteLevels ((finProdFinEquiv (m := l*g.m) (n := k)).symm b).1 : ℝ)
  have ha_apply (i : Fin l) (x : Fin g.m × Fin k) :
      a (g.siteIndex k (i,x)) = (i.val : ℝ) + 1 := by
    dsimp only [a]
    rw [g.siteIndex_apply, Equiv.symm_apply_apply]
    unfold siteLevels
    rw [Equiv.symm_apply_apply, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  have hA : g.lift k g.A = diagonal a := by
    rw [ha]
    exact Channel.lift_diagonal (g.H 0 0) k g.siteLevels
  rw [hA]
  constructor
  · intro hc
    apply g.site_ext k
    intro i j
    ext x y
    simp only [siteBlock, siteAssemble_apply]
    by_cases h : i = j
    · subst j
      simp
    · rw [ite_eq_right h]
      have he := congr_fun (congr_fun hc (g.siteIndex k (i,x))) (g.siteIndex k (j,y))
      rw [diagonal_mul, mul_diagonal, ha_apply, ha_apply,
        add_mul, mul_add, one_mul, mul_one, add_right_cancel_iff] at he
      have hi : (i.val : ℝ) ≠ j.val := by
        exact_mod_cast fun e => h (Fin.ext e)
      exact (mul_eq_zero.mp (show ((i.val : ℝ) - j.val) *
        Q (g.siteIndex k (i,x)) (g.siteIndex k (j,y)) = 0 by
          rw [sub_mul, mul_comm (j.val : ℝ), he, sub_self])).resolve_left
          (sub_ne_zero.mpr hi)
  · intro hQ
    rw [hQ]
    apply g.site_ext k
    intro i j
    ext x y
    simp only [siteBlock, diagonal_mul, mul_diagonal, siteAssemble_apply, ha_apply]
    by_cases h : i = j
    · subst j
      simp only [↓reduceIte]
      exact mul_comm _ _
    · simp [h]

theorem block_iff_siteAssemble (k : ℕ) (ha : g.A = diagonal g.siteLevels)
    (Q : Sq (l*g.m*k)) :
    g.block k Q ↔ ∃ U : Fin l → g.SiteMatrix k,
      Q = g.siteAssemble k U ∧ ∀ i, (U i)ᵀ = U i ∧ U i * U i = U i := by
  rw [block, g.commutes_siteLevels_iff k ha]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨_, he, (g.projection_siteAssemble_iff k _).mp (by simpa only [← he] using hp)⟩
  · rintro ⟨U, rfl, hU⟩
    exact ⟨(g.projection_siteAssemble_iff k _).mpr hU, by simp only [siteBlock_siteAssemble]⟩

theorem siteBlock_lift (k : ℕ) (M : Matrix (Fin (l*g.m)) (Fin (l*g.m)) ℚ)
    (i j : Fin l) (x y : Fin g.m × Fin k) :
    g.siteBlock k (g.lift k M) i j x y =
      if x.2 = y.2 then (M (finProdFinEquiv (i,x.1)) (finProdFinEquiv (j,y.1)) : ℝ)
      else 0 := by
  simp only [siteBlock, siteIndex_apply]
  exact Channel.lift_apply (g.H 0 0) k M _ _ _ _

private theorem frobSq_entries {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    Tangent.frobSq M = ∑ x, ∑ y, M x y * M x y := by
  simp only [Tangent.frobSq, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

theorem frobSq_siteBlocks (k : ℕ) (M : Sq (l*g.m*k)) :
    Tangent.frobSq M = ∑ i, ∑ j, Tangent.frobSq (g.siteBlock k M i j) := by
  simp only [frobSq_entries]
  rw [← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [siteBlock]
  calc
    _ = ∑ x : Fin g.m × Fin k, ∑ j : Fin l, ∑ y : Fin g.m × Fin k,
        M (g.siteIndex k (i,x)) (g.siteIndex k (j,y)) *
          M (g.siteIndex k (i,x)) (g.siteIndex k (j,y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
    _ = _ := Finset.sum_comm (f := fun x j =>
      ∑ y : Fin g.m × Fin k, M (g.siteIndex k (i,x)) (g.siteIndex k (j,y)) *
        M (g.siteIndex k (i,x)) (g.siteIndex k (j,y)))

theorem siteBlock_comm (k : ℕ) (M : Sq (l*g.m*k))
    (Q : Fin l → g.SiteMatrix k) (i j : Fin l) :
    g.siteBlock k (Tangent.comm (g.siteAssemble k Q) M) i j =
      Q i * g.siteBlock k M i j - g.siteBlock k M i j * Q j := by
  change g.siteBlock k (g.siteAssemble k Q * M) i j -
    g.siteBlock k (M * g.siteAssemble k Q) i j = _
  rw [g.siteBlock_mul_assemble_left, g.siteBlock_mul_assemble_right]

theorem trace_mul_siteAssemble (k : ℕ) (M : Sq (l*g.m*k)) (Q : Fin l → g.SiteMatrix k) :
    (M * g.siteAssemble k Q).trace = ∑ i, (g.siteBlock k M i i * Q i).trace := by
  rw [Matrix.trace, ← Equiv.sum_comp (g.siteIndex k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (g.siteBlock k (M * g.siteAssemble k Q) i i).trace = _
  rw [g.siteBlock_mul_assemble_right]

/-- The normalized contribution of one oriented edge. -/
def siteEdge (k : ℕ) (Q : Fin l → g.SiteMatrix k) (i j : Fin l) : ℝ :=
  Edge.edgeSq (Q i) (g.siteBlock k (g.lift k g.K) i j) (Q j)

/-- Each edge contributes half in each of its two orientations. -/
def orderedSiteScore (k : ℕ) (Q : Fin l → g.SiteMatrix k) : ℝ :=
  (∑ i, Edge.tau (g.siteBlock k (g.lift k g.R) i i * Q i)) +
    (∑ i, ∑ j, g.siteEdge k Q i j) / 2

/-- The score in the paper, with each edge above the diagonal counted once. -/
def siteScore (k : ℕ) (Q : Fin l → g.SiteMatrix k) : ℝ :=
  (∑ i, Edge.tau (g.siteBlock k (g.lift k g.R) i i * Q i)) +
    (∑ i, ∑ j, if i < j then g.siteEdge k Q i j else 0)

theorem blocks_eq_orderedSiteScore (k : ℕ) (hk : 0 < k) {Q : Fin l → g.SiteMatrix k}
    (hQ : g.block k (g.siteAssemble k Q)) :
    g.blocks k (g.siteAssemble k Q) = (g.m : ℝ) * k * g.orderedSiteScore k Q := by
  rw [g.blocks_edge k hQ, g.trace_mul_siteAssemble, g.frobSq_siteBlocks]
  simp only [g.siteBlock_comm, orderedSiteScore, siteEdge, Edge.edgeSq, Edge.sqNorm,
    Edge.tau, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  let d : ℝ := (g.m : ℝ) * k
  have hd : d ≠ 0 := by
    have := g.positive
    positivity
  change _ = d * (_ + _ / 2)
  have hdiv (a : ℝ) : d * (a / ((g.m : ℝ) * k)) = a := mul_div_cancel₀ a hd
  rw [mul_add, ← mul_div_assoc d _ 2]
  simp only [Finset.mul_sum, hdiv, Tangent.frobSq]

theorem siteBlock_lift_skew (k : ℕ) (hK : g.Kᵀ = -g.K) (i j : Fin l) :
    g.siteBlock k (g.lift k g.K) j i = -(g.siteBlock k (g.lift k g.K) i j)ᵀ := by
  ext x y
  rw [Matrix.neg_apply, transpose_apply, g.siteBlock_lift, g.siteBlock_lift]
  by_cases h : x.2 = y.2
  · rw [ite_eq_left h, ite_eq_left h.symm]
    have h' := congr_fun (congr_fun hK (finProdFinEquiv (i,y.1))) (finProdFinEquiv (j,x.1))
    have hr : g.K (finProdFinEquiv (j,x.1)) (finProdFinEquiv (i,y.1)) =
        -g.K (finProdFinEquiv (i,y.1)) (finProdFinEquiv (j,x.1)) := h'
    exact_mod_cast hr
  · simp [h, Ne.symm h]

theorem siteEdge_symm (k : ℕ) (hK : g.Kᵀ = -g.K) (Q : Fin l → g.SiteMatrix k)
    (hQ : ∀ i, (Q i)ᵀ = Q i) (i j : Fin l) : g.siteEdge k Q j i = g.siteEdge k Q i j := by
  unfold siteEdge Edge.edgeSq Edge.sqNorm Edge.tau
  rw [g.siteBlock_lift_skew k hK i j]
  let b := g.siteBlock k (g.lift k g.K) i j
  have he : Q j * (-bᵀ) - (-bᵀ) * Q i = (Q i * b - b * Q j)ᵀ := by
    simp only [transpose_sub, transpose_mul, hQ, mul_neg, neg_mul, neg_sub_neg]
  rw [he, transpose_transpose, trace_mul_comm]

theorem siteEdge_self (k : ℕ)
    (hK : ∀ (i : Fin l) (x y : Fin g.m), g.K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0)
    (Q : Fin l → g.SiteMatrix k) (i : Fin l) : g.siteEdge k Q i i = 0 := by
  have hz : g.siteBlock k (g.lift k g.K) i i = 0 := by
    ext x y
    simp [g.siteBlock_lift, hK]
  simp [siteEdge, Edge.edgeSq, Edge.sqNorm, Edge.tau, hz]

theorem orderedSiteScore_eq_siteScore (k : ℕ) (hK : g.Kᵀ = -g.K)
    (hzero : ∀ (i : Fin l) (x y : Fin g.m),
      g.K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0)
    (Q : Fin l → g.SiteMatrix k) (hQ : ∀ i, (Q i)ᵀ = Q i) :
    g.orderedSiteScore k Q = g.siteScore k Q := by
  let edge := g.siteEdge k Q
  let above := fun i j => if i < j then edge i j else 0
  have split (i j : Fin l) : edge i j = above i j + above j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [above, hij, not_lt_of_ge hij.le]
    · subst j
      simp [above, edge, g.siteEdge_self k hzero]
    · simp [above, hij, not_lt_of_ge hij.le, edge, g.siteEdge_symm k hK Q hQ i j]
  have hsum : ∑ i, ∑ j, edge i j = (∑ i, ∑ j, above i j) + ∑ i, ∑ j, above i j := by
    calc
      _ = ∑ i, ∑ j, (above i j + above j i) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => split i j
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => above j i)]
  unfold orderedSiteScore siteScore
  change _ + (∑ i, ∑ j, edge i j) / 2 = _ + ∑ i, ∑ j, above i j
  rw [hsum, add_div, add_halves]

theorem blocks_eq_siteScore (k : ℕ) (hk : 0 < k) (hK : g.Kᵀ = -g.K)
    (hzero : ∀ (i : Fin l) (x y : Fin g.m),
      g.K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0)
    {Q : Fin l → g.SiteMatrix k} (hQ : g.block k (g.siteAssemble k Q)) :
    g.blocks k (g.siteAssemble k Q) = (g.m : ℝ) * k * g.siteScore k Q := by
  rw [g.blocks_eq_orderedSiteScore k hk hQ,
    g.orderedSiteScore_eq_siteScore k hK hzero Q
      (fun i => ((g.projection_siteAssemble_iff k Q).mp hQ.1 i).1)]


theorem game_of_siteScore {c : Nat.Partrec.Code} {Δ : ℚ}
    (ha : g.A = diagonal g.siteLevels) (hK : g.Kᵀ = -g.K)
    (hzero : ∀ (i : Fin l) (x y : Fin g.m),
      g.K (finProdFinEquiv (i,x)) (finProdFinEquiv (i,y)) = 0)
    (yes : (c.eval 0).Dom → ∃ k : ℕ, 0 < k ∧ ∃ Q : Fin l → g.SiteMatrix k,
      (∀ i, Edge.IsProjection (Q i)) ∧
      (∑ i, (Q i).trace) = ((l*g.m:ℕ) : ℝ) * k / 2 ∧
      (g.b : ℝ) ≤ g.siteScore k Q)
    (no : ¬ (c.eval 0).Dom → ∀ k : ℕ, 0 < k → ∀ Q : Fin l → g.SiteMatrix k,
      (∀ i, Edge.IsProjection (Q i)) → g.siteScore k Q ≤ (g.b : ℝ) - Δ) :
    g.Game c Δ := by
  constructor
  · intro hc
    obtain ⟨k, hk, Q, hQ, htrace, hscore⟩ := yes hc
    have hblock : g.block k (g.siteAssemble k Q) :=
      (g.block_iff_siteAssemble k ha _).mpr ⟨Q, rfl, hQ⟩
    refine ⟨k, hk, _, hblock, (g.trace_siteAssemble k Q).trans htrace, ?_⟩
    rw [g.blocks_eq_siteScore k hk hK hzero hblock]
    exact mul_le_mul_of_nonneg_left hscore (by positivity)
  · intro hc k hk Q hQ
    obtain ⟨U, rfl, hU⟩ := (g.block_iff_siteAssemble k ha Q).mp hQ
    rw [g.blocks_eq_siteScore k hk hK hzero hQ]
    exact mul_le_mul_of_nonneg_left (no hc k hk U hU) (by positivity)

end Capacity.Data
