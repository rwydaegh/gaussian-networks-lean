import Capacity.Ports
import Capacity.Ties

/-! The integer linear coefficients and signed product terms in the
expansion of the port loss. Edges retain the identity of each occurrence. -/

namespace Capacity.LossExpansion

open Matrix BigOperators
open scoped Matrix.Norms.Frobenius

variable {X A T G K : Type*} {U : X → Type*}

abbrev Site (U : X → Type*) (A : Type*) := (Σ x, U x) × A

/-- Move a point within its fibre, retaining the answer. -/
def move (step : G → ∀ x, Equiv.Perm (U x)) (g : G) : Equiv.Perm (Site U A) where
  toFun i := (⟨i.1.1, step g i.1.1 i.1.2⟩, i.2)
  invFun i := (⟨i.1.1, (step g i.1.1).symm i.1.2⟩, i.2)
  left_inv := by
    rintro ⟨⟨x, p⟩, a⟩
    simp
  right_inv := by
    rintro ⟨⟨x, p⟩, a⟩
    simp

abbrev SamePointEdge (U : X → Type*) (A : Type*) [LT A] :=
  {e : Site U A × A // e.1.2 < e.2}

abbrev LosingEdge (game : Capacity.Ports.Game U A T) :=
  Σ t : T, {a : A × A // a ∈ game.losing t}

abbrev NegativeEdge [LT A] (game : Capacity.Ports.Game U A T) :=
  SamePointEdge U A ⊕ LosingEdge game

abbrev PositiveEdge (step : G → ∀ x, Equiv.Perm (U x)) :=
  {e : G × Site U A // move step e.1 e.2 ≠ e.2}

abbrev EdgeType [LT A] (game : Capacity.Ports.Game U A T)
    (step : G → ∀ x, Equiv.Perm (U x)) :=
  NegativeEdge game ⊕ PositiveEdge (A := A) step

variable [LinearOrder A]

def row {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)} :
    EdgeType game step → Site U A
  | .inl (.inl e) => e.val.1
  | .inl (.inr e) => (game.port (e.1, false), e.2.val.1)
  | .inr e => e.val.2

def col {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)} :
    EdgeType game step → Site U A
  | .inl (.inl e) => (e.val.1.1, e.val.2)
  | .inl (.inr e) => (game.port (e.1, true), e.2.val.2)
  | .inr e => move step e.val.1 e.val.2

def sign {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)} :
    EdgeType game step → Bool
  | .inl _ => false
  | .inr _ => true

theorem row_ne_col {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)}
    (e : EdgeType game step) : row e ≠ col e := by
  rcases e with (e | e) | e
  · intro h
    exact e.property.ne (congrArg Prod.snd h)
  · intro h
    have hport := game.port_injective (congrArg Prod.fst h)
    cases congrArg Prod.snd hport
  · exact e.property.symm

private def rowLabel {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)} :
    EdgeType game step → (A ⊕ A) ⊕ G
  | .inl (.inl e) => .inl (.inl e.val.2)
  | .inl (.inr e) => .inl (.inr e.2.val.2)
  | .inr e => .inr e.val.1

private def colLabel {game : Capacity.Ports.Game U A T} {step : G → ∀ x, Equiv.Perm (U x)} :
    EdgeType game step → (A ⊕ A) ⊕ G
  | .inl (.inl e) => .inl (.inl e.val.1.2)
  | .inl (.inr e) => .inl (.inr e.2.val.1)
  | .inr e => .inr e.val.1

private theorem eq_of_row_label {game : Capacity.Ports.Game U A T}
    {step : G → ∀ x, Equiv.Perm (U x)} {e f : EdgeType game step}
    (hrow : row e = row f) (hlabel : rowLabel e = rowLabel f) : e = f := by
  rcases e with (e | ⟨t, e⟩) | e <;> rcases f with (f | ⟨t', f⟩) | f <;>
    simp only [rowLabel, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hlabel
  · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Prod.ext hrow hlabel))
  · have ht : t = t' := congrArg Prod.fst (game.port_injective (congrArg Prod.fst hrow))
    subst t'
    have h : e = f := Subtype.ext (Prod.ext (congrArg Prod.snd hrow) hlabel)
    simp [h]
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext hlabel hrow))

private theorem eq_of_col_label {game : Capacity.Ports.Game U A T}
    {step : G → ∀ x, Equiv.Perm (U x)} {e f : EdgeType game step}
    (hcol : col e = col f) (hlabel : colLabel e = colLabel f) : e = f := by
  rcases e with (e | ⟨t, e⟩) | e <;> rcases f with (f | ⟨t', f⟩) | f <;>
    simp only [colLabel, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hlabel
  · have hp := congrArg (fun i : Site U A => i.1) hcol
    change e.val.1.1 = f.val.1.1 at hp
    have ha := congrArg (fun i : Site U A => i.2) hcol
    change e.val.2 = f.val.2 at ha
    exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Prod.ext (Prod.ext hp hlabel) ha))
  · have ht : t = t' := congrArg Prod.fst (game.port_injective (congrArg Prod.fst hcol))
    subst t'
    have h : e = f := Subtype.ext (Prod.ext hlabel (congrArg (fun i : Site U A => i.2) hcol))
    simp [h]
  · have H : move step f.val.1 e.val.2 = move step f.val.1 f.val.2 := by
      change move step e.val.1 e.val.2 = move step f.val.1 f.val.2 at hcol
      simpa only [hlabel] using hcol
    exact congrArg Sum.inr (Subtype.ext (Prod.ext hlabel ((move step f.val.1).injective H)))

variable [DecidableEq X] [∀ x, DecidableEq (U x)]
variable [Fintype X] [∀ x, Fintype (U x)] [Fintype A] [Fintype T] [Fintype G]

instance (game : Capacity.Ports.Game U A T) : Fintype (LosingEdge game) := by
  unfold LosingEdge
  infer_instance

/-- The uniform upper bound for both signed bipartite degrees. -/
def degreeBound (A G : Type*) [Fintype A] [Fintype G] : ℕ :=
  2 * Fintype.card A + Fintype.card G

private theorem degree_le (game : Capacity.Ports.Game U A T)
    (step : G → ∀ x, Equiv.Perm (U x)) (endpoint : EdgeType game step → Site U A)
    (label : EdgeType game step → (A ⊕ A) ⊕ G)
    (hlabel : ∀ {e f}, endpoint e = endpoint f → label e = label f → e = f)
    (s : Bool) (i : Site U A) :
    (Finset.univ.filter fun e => sign e = s ∧ endpoint e = i).card ≤ degreeBound A G := by
  let S := Finset.univ.filter fun e => sign e = s ∧ endpoint e = i
  have hc : Fintype.card S ≤ Fintype.card ((A ⊕ A) ⊕ G) := by
    apply Fintype.card_le_of_injective (fun e : S => label e.1)
    intro e f h
    apply Subtype.ext
    have he := (Finset.mem_filter.mp (show e.val ∈ S from e.property)).2.2
    have hf := (Finset.mem_filter.mp (show f.val ∈ S from f.property)).2.2
    exact hlabel (he.trans hf.symm) h
  rw [Fintype.card_coe] at hc
  simpa only [degreeBound, Fintype.card_sum, two_mul] using hc

theorem row_degree (game : Capacity.Ports.Game U A T)
    (step : G → ∀ x, Equiv.Perm (U x)) (s : Bool) (i : Site U A) :
    (Finset.univ.filter fun e : EdgeType game step => sign e = s ∧ row e = i).card ≤
      degreeBound A G :=
  degree_le game step row rowLabel eq_of_row_label s i

theorem col_degree (game : Capacity.Ports.Game U A T)
    (step : G → ∀ x, Equiv.Perm (U x)) (s : Bool) (i : Site U A) :
    (Finset.univ.filter fun e : EdgeType game step => sign e = s ∧ col e = i).card ≤
      degreeBound A G :=
  degree_le game step col colLabel eq_of_col_label s i

def movingCount (step : G → ∀ x, Equiv.Perm (U x)) (i : Site U A) : ℕ :=
  (Finset.univ.filter fun g => move step g i ≠ i).card

/-- Each nonfixed comparison contributes a negative linear term at each
end. The permutation action makes their counts equal across the two ends. -/
def linear (step : G → ∀ x, Equiv.Perm (U x)) (i : Site U A) : ℤ :=
  1 - 2 * (movingCount step i : ℤ)

omit [Fintype X] [∀ x, Fintype (U x)] [Fintype A] in
theorem linear_range (step : G → ∀ x, Equiv.Perm (U x)) (i : Site U A) :
    1 - 2 * (Fintype.card G : ℤ) ≤ linear step i ∧ linear step i ≤ 1 := by
  have h := Finset.card_filter_le (s := (Finset.univ : Finset G)) (fun g => move step g i ≠ i)
  rw [Finset.card_univ] at h
  change movingCount step i ≤ Fintype.card G at h
  unfold linear
  omega

private theorem sum_subtype_ite {V : Type*} [Fintype V] (p : V → Prop)
    [DecidablePred p] (f : V → ℝ) :
    (∑ e : {v // p v}, f e) = ∑ v, if p v then f v else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

omit [DecidableEq X] [∀ x, DecidableEq (U x)] [Fintype X] [∀ x, Fintype (U x)] in
private theorem oriented_pairs (f : A → A → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ a, ∑ b, f a b) = (∑ a, f a a) + 2 * ∑ e : {e : A × A // e.1 < e.2}, f e.val.1 e.val.2 := by
  have hpart (a b : A) : f a b =
      (if a = b then f a b else 0) +
        (if a < b then f a b else 0) + (if b < a then f a b else 0) := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne', not_lt_of_ge h.le]
  have hswap :
      (∑ e : A × A, if e.2 < e.1 then f e.1 e.2 else 0) =
        ∑ e : A × A, if e.1 < e.2 then f e.1 e.2 else 0 := by
    calc
      _ = ∑ e : A × A, (fun p : A × A => if p.1 < p.2 then f p.1 p.2 else 0)
          ((Equiv.prodComm A A) e) := by
        apply Finset.sum_congr rfl
        intro e _
        change (if e.2 < e.1 then f e.1 e.2 else 0) = (if e.2 < e.1 then f e.2 e.1 else 0)
        rw [hf e.1 e.2]
      _ = _ := Equiv.sum_comp (Equiv.prodComm A A) (fun p => if p.1 < p.2 then f p.1 p.2 else 0)
  have heq : (∑ e : A × A, if e.1 = e.2 then f e.1 e.2 else 0) = ∑ a, f a a := by
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ e : A × A, f e.1 e.2 := (Fintype.sum_prod_type _).symm
    _ = (∑ e : A × A, if e.1 = e.2 then f e.1 e.2 else 0) +
          (∑ e : A × A, if e.1 < e.2 then f e.1 e.2 else 0) +
            (∑ e : A × A, if e.2 < e.1 then f e.1 e.2 else 0) := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => hpart e.1 e.2
    _ = _ := by
      rw [heq, hswap, sum_subtype_ite (fun e : A × A => e.1 < e.2) (fun e => f e.1 e.2)]
      ring

noncomputable section

open Capacity.Edge

variable [Fintype K] [DecidableEq K]
local notation "Mat" => Matrix K K ℝ
local notation "Point" => (Σ x, U x)

omit [DecidableEq K] in
private theorem tau_sum {V : Type*} [Fintype V] (f : V → Mat) :
    tau (∑ v, f v) = ∑ v, tau (f v) := by
  simp only [tau, trace_sum, Finset.sum_div]

private theorem norm_sq_div (M : Mat) :
    ‖M‖ ^ 2 / Fintype.card K = sqNorm M := by
  unfold sqNorm tau
  congr 1
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
      Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    simp only [pow_two]
  · positivity

omit [DecidableEq X] [∀ x, DecidableEq (U x)] [Fintype X] [∀ x, Fintype (U x)] in
private theorem completeness_point [Nonempty K] (Q : A → Mat) (hQ : ∀ a, IsProjection (Q a)) :
    sqNorm ((∑ a, Q a) - 1) = 1 - (∑ a, tau (Q a)) +
      2 * ∑ e : {e : A × A // e.1 < e.2}, tau (Q e.val.1 * Q e.val.2) := by
  let S := ∑ a, Q a
  have hsym : Sᵀ = S := by simp only [S, transpose_sum, (hQ _).1]
  have hS : ((S - 1)ᵀ * (S - 1)) = S * S - S - S + 1 := by
    rw [transpose_sub, transpose_one, hsym]
    noncomm_ring
  have hk : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hexp : sqNorm (S - 1) = tau (S * S) - 2 * tau S + 1 := by
    rw [sqNorm, hS]
    simp only [tau, trace_add, trace_sub, trace_one]
    rw [add_div, div_self hk]
    ring
  have hprod : tau (S * S) = ∑ a, ∑ b, tau (Q a * Q b) := by
    rw [show S = (∑ a, Q a) from rfl, Finset.sum_mul, tau_sum]
    simp only [Finset.mul_sum, tau_sum]
  have hedge := oriented_pairs (fun a b => tau (Q a * Q b))
    (fun a b => congrArg (fun t : ℝ => t / Fintype.card K) (trace_mul_comm (Q a) (Q b)))
  simp only [(hQ _).2] at hedge
  rw [hexp, hprod, hedge, tau_sum]
  ring

omit [DecidableEq K] in
private theorem projection_diff (P Q : Mat) (hP : IsProjection P) (hQ : IsProjection Q) :
    sqNorm (P - Q) = tau P + tau Q - 2 * tau (P * Q) := by
  unfold sqNorm
  simp only [transpose_sub, hP.1, hQ.1, sub_mul, mul_sub, hP.2, hQ.2, tau, trace_sub,
    trace_mul_comm Q P]
  ring

omit [DecidableEq X] [∀ x, DecidableEq (U x)] in
private theorem completeness_sum [Nonempty K] (Q : Site U A → Mat)
    (hQ : ∀ i, IsProjection (Q i)) :
    (∑ p : Point, sqNorm ((∑ a, Q (p, a)) - 1)) =
      Fintype.card Point - (∑ i, tau (Q i)) +
        2 * ∑ e : SamePointEdge U A, tau (Q e.val.1 * Q (e.val.1.1, e.val.2)) := by
  have hsame :
      (∑ e : SamePointEdge U A, tau (Q e.val.1 * Q (e.val.1.1, e.val.2))) =
        ∑ p : Point, ∑ e : {e : A × A // e.1 < e.2}, tau (Q (p, e.val.1) * Q (p, e.val.2)) := by
    calc
      _ = ∑ p : Point, ∑ a : A, ∑ b : A,
          if a < b then tau (Q (p, a) * Q (p, b)) else 0 := by
        rw [sum_subtype_ite (fun e : Site U A × A => e.1.2 < e.2)
          (fun e => tau (Q e.1 * Q (e.1.1, e.2)))]
        simp only [Fintype.sum_prod_type]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [sum_subtype_ite (fun e : A × A => e.1 < e.2)
          (fun e => tau (Q (p, e.1) * Q (p, e.2))), Fintype.sum_prod_type]
  rw [hsame, Fintype.sum_prod_type]
  have hlocal (p : Point) := completeness_point (fun a => Q (p, a)) (fun a => hQ (p, a))
  simp_rw [hlocal]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.mul_sum]

omit [LinearOrder A] [DecidableEq X] [∀ x, DecidableEq (U x)] [Fintype X]
  [∀ x, Fintype (U x)] [Fintype A] [DecidableEq K] in
private theorem losing_sum (game : Capacity.Ports.Game U A T) (Q : Site U A → Mat) :
    (∑ t, ∑ ab ∈ game.losing t,
      tau (Q (game.port (t, false), ab.1) * Q (game.port (t, true), ab.2))) =
        ∑ e : LosingEdge game,
          tau (Q (game.port (e.1, false), e.2.val.1) * Q (game.port (e.1, true), e.2.val.2)) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (Finset.sum_coe_sort (game.losing t)
    (fun ab => tau (Q (game.port (t, false), ab.1) * Q (game.port (t, true), ab.2)))).symm

omit [DecidableEq K] in
private theorem comparison_linear (step : G → ∀ x, Equiv.Perm (U x)) (Q : Site U A → Mat) :
    (∑ g, ∑ i : Site U A, if move step g i ≠ i then tau (Q i) else 0) =
      ∑ i : Site U A, (movingCount step i : ℝ) * tau (Q i) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, movingCount]

omit [DecidableEq K] [Fintype G] in
private theorem comparison_linear_move (step : G → ∀ x, Equiv.Perm (U x))
    (Q : Site U A → Mat) (g : G) :
    (∑ i : Site U A, if move step g i ≠ i then tau (Q (move step g i)) else 0) =
      ∑ i : Site U A, if move step g i ≠ i then tau (Q i) else 0 := by
  have hm (i : Site U A) :
      move step g (move step g i) ≠ move step g i ↔ move step g i ≠ i :=
    not_congr ((move step g).injective.eq_iff)
  simpa only [hm] using Equiv.sum_comp (move step g)
    (fun i => if move step g i ≠ i then tau (Q i) else 0)

omit [DecidableEq K] in
private theorem consistency_sum (step : G → ∀ x, Equiv.Perm (U x)) (Q : Site U A → Mat)
    (hQ : ∀ i, IsProjection (Q i)) :
    (∑ g, ∑ i : Site U A, sqNorm (Q i - Q (move step g i))) =
      2 * (∑ i : Site U A, (movingCount step i : ℝ) * tau (Q i)) -
        2 * ∑ e : PositiveEdge (A := A) step, tau (Q e.val.2 * Q (move step e.val.1 e.val.2)) := by
  have hterm (g : G) (i : Site U A) :
      sqNorm (Q i - Q (move step g i)) =
        (if move step g i ≠ i then tau (Q i) else 0) +
          (if move step g i ≠ i then tau (Q (move step g i)) else 0) -
            2 * (if move step g i ≠ i then tau (Q i * Q (move step g i)) else 0) := by
    by_cases h : move step g i = i
    · simp [h, sqNorm, tau]
    · simpa only [ite_eq_left h] using projection_diff _ _ (hQ _) (hQ _)
  rw [sum_subtype_ite (fun e : G × Site U A => move step e.1 e.2 ≠ e.2)
    (fun e => tau (Q e.2 * Q (move step e.1 e.2))),
    Fintype.sum_prod_type (fun e : G × Site U A =>
      if move step e.1 e.2 ≠ e.2 then tau (Q e.2 * Q (move step e.1 e.2)) else 0)]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    comparison_linear_move]
  rw [← two_mul, comparison_linear]

/-- Expand the loss into its constant part, integer linear coefficients, and
signed products. The endpoints and the signs depend on the game alone. -/
theorem loss_eq (game : Capacity.Ports.Game U A T) (step : G → ∀ x, Equiv.Perm (U x))
    [Nonempty K] (Q : Site U A → Mat) (hQ : ∀ i, IsProjection (Q i)) :
    Capacity.Ports.loss game (fun g x => step g x) (fun p a => Q (p, a)) =
      Fintype.card Point - (∑ i : Site U A, (linear step i : ℝ) * tau (Q i)) -
        2 * ∑ e : EdgeType game step, Capacity.Ties.sign (sign e) * tau (Q (row e) * Q (col e)) := by
  unfold Capacity.Ports.loss Capacity.Ports.rawLoss Capacity.Ports.defect
    Capacity.Ports.testTotal Capacity.Ports.consistency
  simp only [add_div, mul_div_assoc, Finset.sum_div, norm_sq_div]
  change ((∑ p : Point, sqNorm ((∑ a, Q (p, a)) - 1)) +
    2 * (∑ t, ∑ ab ∈ game.losing t, tau (Q (game.port (t, false), ab.1) *
      Q (game.port (t, true), ab.2))) +
        (∑ g, ∑ p : Point, ∑ a, sqNorm (Q (p, a) - Q (move step g (p, a))))) = _
  rw [completeness_sum Q hQ, losing_sum game Q]
  have hflat (g : G) : (∑ p : Point, ∑ a, sqNorm (Q (p, a) - Q (move step g (p, a)))) =
      ∑ i : Site U A, sqNorm (Q i - Q (move step g i)) :=
    (Fintype.sum_prod_type (fun i : Site U A => sqNorm (Q i - Q (move step g i)))).symm
  simp_rw [hflat]
  rw [consistency_sum step Q hQ]
  simp only [Fintype.sum_sum_type, Capacity.Ties.sign, sign, row, col, Bool.false_eq_true,
    ite_false, ite_true, neg_one_mul, one_mul, Finset.sum_neg_distrib, linear, Int.cast_sub,
    Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_assoc]
  ring

omit [LinearOrder A] [DecidableEq X] [∀ x, DecidableEq (U x)] in
/-- Each contribution to the port loss on orthogonal projections is nonnegative. -/
theorem loss_nonneg (game : Capacity.Ports.Game U A T)
    (step : G → ∀ x, Equiv.Perm (U x)) (Q : Site U A → Mat) (hQ : ∀ i, IsProjection (Q i)) :
    0 ≤ Capacity.Ports.loss game (fun g x => step g x) (fun p a => Q (p, a)) := by
  have htrace (P S : Mat) (hP : IsProjection P) (hS : IsProjection S) :
      0 ≤ (P * S).trace := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (P * S)).trace_nonneg
    rw [conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, hP.1, hS.1] at h
    have hprod : S * P * (P * S) = S * (P * P) * S := by simp only [mul_assoc]
    rwa [hprod, hP.2, trace_mul_cycle, hS.2, trace_mul_comm S P] at h
  have htest : 0 ≤ Capacity.Ports.testTotal game (fun p a => Q (p, a)) := by
    apply Finset.sum_nonneg
    intro t _
    apply Finset.sum_nonneg
    intro ab _
    exact htrace _ _ (hQ _) (hQ _)
  unfold Capacity.Ports.loss Capacity.Ports.rawLoss
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hd : 0 ≤ Capacity.Ports.defect (fun p a => Q (p, a)) := by
    unfold Capacity.Ports.defect
    positivity
  have hc : 0 ≤ Capacity.Ports.consistency (fun g x => step g x) (fun p a => Q (p, a)) := by
    unfold Capacity.Ports.consistency
    positivity
  positivity

/-- The diagonal-register objective on a projection block family. -/
theorem expand (game : Capacity.Ports.Game U A T) (step : G → ∀ x, Equiv.Perm (U x))
    [Nonempty K] [Nonempty Point] [Nonempty A] (Q : Site U A → Mat) (hQ : ∀ i, IsProjection (Q i)) :
    -Capacity.Ports.loss game (fun g x => step g x) (fun p a => Q (p, a)) /
        Fintype.card (Site U A) =
      -1 / (Fintype.card A : ℝ) + ((∑ i : Site U A, (linear step i : ℝ) * tau (Q i)) +
        2 * ∑ e : EdgeType game step, Capacity.Ties.sign (sign e) * tau (Q (row e) * Q (col e))) /
          Fintype.card (Site U A) := by
  rw [loss_eq game step Q hQ, Fintype.card_prod, Nat.cast_mul]
  have hp : (Fintype.card Point : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

end
end Capacity.LossExpansion
